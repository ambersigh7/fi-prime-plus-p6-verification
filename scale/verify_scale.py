"""Compile and replay the scale extension after proofs/verify80.py. Python 3.10+."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent
PIN = "a12943ee69820f720a0f977bab0fc35298652552"
TARGETS = {
    "LocalMass": {"local_mass"},
    "JointWindows": {"joint_volume", "Compatible.separate"},
    "Response": {"entropy", "exponent", "prescribe", "normalized_response"},
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="pinned built upstream")
    parser.add_argument("base", type=Path, help="trusted build from proofs/verify80.py")
    parser.add_argument("--out", type=Path, default=Path("checked-scale"))
    parser.add_argument("--fresh", action="store_true", help="replay the full import closure")
    args = parser.parse_args()
    repo, base, out = (p.resolve() for p in (args.checkout, args.base, args.out))
    manifest = json.loads((repo / "lake-manifest.json").read_text(encoding="utf8"))
    pins = {repo: PIN}
    for pkg in manifest["packages"]:
        pins[repo / ".lake/packages" / pkg["name"]] = pkg["rev"]
    for path, rev in pins.items():
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True)
        if head.strip() != rev:
            raise RuntimeError(f"Wrong revision of {path.name}")
    if subprocess.check_output(["git", "--no-optional-locks", "status", "--porcelain"], cwd=repo):
        raise RuntimeError("Use a clean upstream checkout")
    if not (base / "Intervals80.olean").is_file():
        raise RuntimeError("Build proofs/verify80.py first")
    print("Upstream", PIN, "and", len(pins)-1, "dependency revisions checked")
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (out, base))), LEAN_NUM_THREADS="1")

    def run(label, *command):
        log = out / (label + ".log")
        start = time.monotonic()
        with log.open("wb") as stream:
            result = subprocess.run(["lake", "env", *command], cwd=repo, env=env,
                                    stdout=stream, stderr=subprocess.STDOUT)
        print(label, "exit", result.returncode, round(time.monotonic()-start, 1), "s", flush=True)
        if result.returncode:
            raise RuntimeError(f"See {log}")
        return log.read_text(encoding="utf8")

    version = run("version", "lean", "--version")
    if "version 4.36.0," not in version:
        raise RuntimeError(version)
    print(version.strip())
    flags = ("-DautoImplicit=false", "-DwarningAsError=true")
    print("lean", *flags)
    for module, expected in TARGETS.items():
        src = HERE / (module + ".lean")
        print(hashlib.sha256(src.read_bytes()).hexdigest(), src.name)
        data = run(module, "lean", *flags, "-R", str(HERE), "-o", str(out / (module + ".olean")),
                   str(src))
        seen = set()
        for line in data.splitlines():
            if " depends on axioms: " in line:
                name, axioms = line.split(" depends on axioms: ")
                if set(axioms.strip("[]").split(", ")) != AXIOMS:
                    raise RuntimeError(line)
                print(line)
                seen.add(name.strip("'"))
        if seen != {"Rough80.Scale." + target for target in expected}:
            raise RuntimeError(f"Unexpected audit targets in {module}: {seen}")
    if args.fresh:
        run("fresh-Response", "leanchecker", "--fresh", "--verbose", "Response")
    else:
        for module in TARGETS:
            run("replay-" + module, "leanchecker", "--verbose", module)
    print("OK")


if __name__ == "__main__":
    main()
