import Cache.Hashing
open Lean Cache.IO Cache.Hashing
def main (args : List String) : IO Unit := CacheM.run do
  let memo ← getHashMemo ∅
  for (name, h) in memo.filterByRootModules (args.map String.toName) do
    IO.println s!"{name} {h.asLTar}"
