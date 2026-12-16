"""Build this supplement against the pinned upstream checkout. Python 3.10+."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import time

PIN = "a12943ee69820f720a0f977bab0fc35298652552"
MODULES = ("Rough239", "Families239", "WindowMass239", "WindowSwitch239", "WindowSieve239",
           "Intervals239", "Balanced239", "LocalMass239", "JointWindows239", "Response239",
           "Independence239", "Audit239")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {"count239", "plentiful", "rough239", "log_bound", "many_avoiding", "families",
           "concrete", "Window.win_count", "in_intervals", "balanced", "Scale.local_mass",
           "Scale.joint_volume", "Scale.Compatible.separate", "Scale.normalized_response",
           "Scale.entropy", "Scale.exponent", "Scale.prescribe", "Scale.product_bound",
           "Scale.independence", "Scale.total_variation"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="path of the built fi-prime-plus-p6 checkout")
    parser.add_argument("--fresh", action="store_true", help="replay the complete import closure")
    parser.add_argument("--out", type=Path, default=Path("checked239"))
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    repo = args.checkout.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = str(out)

    def run(name, *command):
        print(name, " ".join(command).replace(str(directory), "<source>").replace(str(out), "<out>"), flush=True)
        start = time.monotonic()
        log = out / (name + ".log")
        with log.open("wb") as f:
            status = subprocess.run(command, cwd=repo, env=env, stdout=f, stderr=subprocess.STDOUT)
        print(name, status.returncode, round(time.monotonic()-start, 1), "seconds", flush=True)
        if status.returncode:
            raise RuntimeError(f"See {log}")
        return log.read_text(encoding="utf8")

    manifest = json.loads((repo / "lake-manifest.json").read_text(encoding="utf8"))
    versions = {repo: PIN}
    for p in manifest["packages"]:
        versions[repo / ".lake/packages" / p["name"]] = p["rev"]
    for folder, rev in versions.items():
        current = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=folder, text=True)
        if current.strip() != rev:
            raise RuntimeError(f"Unexpected version of {folder.name}")
    if subprocess.check_output(["git", "--no-optional-locks", "status", "--porcelain"], cwd=repo):
        raise RuntimeError("Please use a clean upstream checkout")
    print("upstream", PIN, "dependency revisions checked", len(versions)-1, flush=True)
    ver = run("version", "lake", "env", "lean", "--version")
    if "version 4.36.0," not in ver:
        raise RuntimeError(ver)
    print(ver.strip(), flush=True)
    seen = set()
    for module in MODULES:
        src = directory / (module + ".lean")
        print(module, hashlib.sha256(src.read_bytes()).hexdigest(), flush=True)
        data = run(module, "lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                   "-R", str(directory), "-o", str(out / (module + ".olean")), str(src))
        for line in data.splitlines():
            if "depends on axioms:" not in line:
                continue
            name, ax = line.split(" depends on axioms: ")
            if set(ax.strip("[]").split(", ")) != AXIOMS:
                raise RuntimeError(line)
            print(line, flush=True)
            seen.add(name.strip("'"))
    if seen != {"Rough239." + s for s in TARGETS}:
        raise RuntimeError(f"Unexpected list of theorems: {seen}")
    if args.fresh:
        run("fresh", "lake", "env", "leanchecker", "--fresh", "--verbose", "Audit239")
    else:
        for module in MODULES:
            run("replay-" + module, "lake", "env", "leanchecker", "--verbose", module)
    print("OK", flush=True)


if __name__ == "__main__":
    main()
