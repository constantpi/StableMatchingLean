#!/usr/bin/env bash
set -euo pipefail

CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

# Read current source headers with the pinned Lean toolchain. No library build is needed.
lean --stdin --run /dev/stdin <<'LEAN'
import Lean

open Lean System

/-- Read the imports in a source file using Lean's module-header parser. -/
private def readImports (path : FilePath) : IO (Array Name) := do
  let (imports, _, messages) ← Elab.parseImports (← IO.FS.readFile path) (some path.toString)
  if messages.hasErrors then
    let errors ← messages.toList.mapM (m := BaseIO) Message.toString
    throw <| IO.userError (String.join errors)
  return imports.map (·.module)

/-- Follow the imports of repository modules from the root's direct imports. -/
private def reachableModules (sources : Std.HashMap Name FilePath)
    (rootImports : Array Name) : IO (Std.HashSet Name) := do
  let mut pending := rootImports
  let mut visited : Std.HashSet Name := {}
  while !pending.isEmpty do
    let moduleName := pending.back!
    pending := pending.pop
    if visited.contains moduleName then
      continue
    if let some path := sources[moduleName]? then
      visited := visited.insert moduleName
      pending := pending ++ (← readImports path)
    else if Name.isPrefixOf `StableMatching moduleName then
      throw <| IO.userError s!"No source file for imported module {moduleName}"
  return visited

/-- Check that every source module below StableMatching/ is reachable from the root. -/
def main : IO UInt32 := do
  let sourceDir : FilePath := "StableMatching"
  let mut sources : Std.HashMap Name FilePath := {}
  for path in ← sourceDir.walkDir do
    if path.extension == some "lean" && !(← path.isDir) then
      let moduleName := (path.withExtension "").components.foldl Name.mkStr Name.anonymous
      sources := sources.insert moduleName path

  let visited ← reachableModules sources (← readImports "StableMatching.lean")
  let missing := sources.toArray.filterMap fun (moduleName, path) =>
    if visited.contains moduleName then none else some path.toString
  if missing.isEmpty then
    IO.println s!"All {sources.size} StableMatching modules are reachable from StableMatching.lean."
    return 0

  IO.eprintln "Lean sources unreachable from StableMatching.lean:"
  for path in missing.qsort (· < ·) do
    IO.eprintln s!"  {path}"
  return 1
LEAN
