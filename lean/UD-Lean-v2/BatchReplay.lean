/-
Based on LeanChecker.lean from Lean 4.37.1 (Apache 2.0).
Copyright (c) 2023 Kim Morrison. Authors Kim Morrison and Sebastian Ullrich.
Change: group the local modules for a single replay over the union of
their external imports. No local proof module is in the starting environment.
-/
import Lean.CoreM
import Lean.Replay
open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let internal := args.map String.toName
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  if args.isEmpty then throw <| IO.userError "Empty module list"
  for mod in internal do
    let file ← findOLean mod
    let mut paths := #[file]
    let server := OLeanLevel.server.adjustFileName file
    if ← server.pathExists then
      paths := paths.push server
      let priv := OLeanLevel.private.adjustFileName file
      if ← priv.pathExists then paths := paths.push priv
    let parts ← readModuleDataParts paths
    if h : parts.size = 0 then throw <| IO.userError s!"No data for {mod}" else
      for dep in parts[0].1.imports do
        if !internal.contains dep.module && !imports.any (fun i => i.module == dep.module) then
          imports := imports.push dep
      let part := parts[parts.size-1].1
      for n in part.constNames, ci in part.constants do
        decls := decls.insert n ci
  let (_, state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  for mod in internal do
    if env.header.moduleNames.contains mod then
      throw <| IO.userError s!"Unexpected prior import {mod}"
  IO.println s!"Replaying {decls.size} declarations in {internal.length} local modules"
  discard <| env.toKernelEnv.replay decls
  IO.println "Kernel replay succeeded."

