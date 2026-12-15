import Lean

open Lean

def project (n : Name) : Bool :=
  [`Conjectures, `Lib, `New, `Main, `Statements].any (·.isPrefixOf n)

def localDecl (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some idx => project env.header.moduleNames[idx.toNat]!

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `Conjectures.Goldbach.Anon12RoughEven
  Lean.withImportModules #[{module := root}] {} fun env => do
    let modules := env.header.moduleNames.filter project
    IO.println s!"Imports (including root): {env.header.moduleNames.size}. Project: {modules.size}."
    IO.FS.writeFile "../imported.txt" (String.intercalate "\n" (modules.toList.map toString))
    let mut parent : Std.HashMap Name Name := {}
    parent := parent.insert root root
    let mut queue := #[root]
    let mut i := 0
    while i < queue.size do
      let n := queue[i]!
      i := i + 1
      let some info := env.find? n | throw <| IO.userError s!"missing {n}"
      for c in info.getUsedConstantsAsSet do
        if localDecl env c && !parent.contains c then
          parent := parent.insert c n
          queue := queue.push c
    IO.println s!"Reachable project declarations: {queue.size}"
    for t in [`New.grh, `Conjectures.Goldbach.Ogp12SieveShift_aux.ss_ray,
              `Conjectures.Goldbach.Ogp12SieveShift_aux.ss_hecke,
              `Conjectures.Goldbach.Ogp12SieveEven_aux.seFinal,
              `Conjectures.Goldbach.Ogp12SieveEven,
              `Conjectures.Goldbach.Ogp12SieveShift] do
      unless parent.contains t do
        IO.println s!"Not reached: {t}"
        continue
      let mut x := t
      let mut chain := [t]
      while x != root do
        x := parent[x]!
        chain := x :: chain
      IO.println <| String.intercalate " -> " (chain.map toString)
