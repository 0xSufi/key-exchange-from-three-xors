import ThreeXorsKeyExchange.Sanity

/-! Lists the definitions that the statements depend on, by module, outside Lean's library and Mathlib. A definition
is followed into its type and its value, and a structure into its fields. Proofs are not followed. Then prints, for
some definitions, a chain of uses that leads to the one opaque constant of `kernels/basis.txt`. -/

open Lean

/-- The constants that the type and the value of `n` mention. -/
def usedBy (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some ci =>
    ci.type.getUsedConstants ++ match ci with
      | .defnInfo d => d.value.getUsedConstants
      | .opaqueInfo d => d.value.getUsedConstants
      | .inductInfo d => d.ctors.toArray
      | _ => #[]

/-- Everything reachable from `starts`, with the constant through which each was first reached. -/
def reach (env : Environment) (starts : List Name) : Std.HashMap Name Name := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  let mut queue := starts.toArray
  for s in starts do parent := parent.insert s s
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    for m in usedBy env n do
      if !parent.contains m then
        parent := parent.insert m n
        queue := queue.push m
  return parent

def statements : List Name :=
  [`ThreeXorsKeyExchange.AnyStretch, `ThreeXorsKeyExchange.AnyStretchProtocol, `ThreeXorsKeyExchange.AnyExponent,
    `ThreeXorsKeyExchange.SevenFifths, `ThreeXorsKeyExchange.MainTheorem, `ThreeXorsKeyExchange.ProtocolTheorem,
    `ThreeXorsKeyExchange.ExchangeIsSecure, `ThreeXorsKeyExchange.QuantumAnyStretch,
    `ThreeXorsKeyExchange.QuantumSevenFifths, `ThreeXorsKeyExchange.QuantumTheorem,
    `ThreeXorsKeyExchange.QuantumExchangeIsSecure, `ThreeXorsKeyExchange.QuantumIncludesClassical]

run_meta do
  let env ← getEnv
  let ours := [`Shared, `ThreeXors, `ThreeXorsKeyExchange, `Common, `Bridges]
  let mut byModule : Std.HashMap Name (Array Name) := {}
  for (n, _) in reach env statements do
    if let some idx := env.getModuleIdxFor? n then
      let module := env.header.moduleNames[idx.toNat]!
      if ours.contains module.getRoot && !n.isInternalDetail then
        byModule := byModule.insert module ((byModule.getD module #[]).push n)
  let modules := byModule.toArray.qsort fun a b => a.1.toString < b.1.toString
  logInfo m!"{modules.size} modules"
  for (module, names) in modules do
    logInfo m!"{module} ({names.size}): {(names.qsort fun a b => a.toString < b.toString).toList}"

run_meta do
  let env ← getEnv
  let target := `String.Internal.append
  for start in [`ThreeXorsKeyExchange.exchange, `ThreeXorsKeyExchange.ExchangeIsSecure,
      `ThreeXorsKeyExchange.QuantumExchangeIsSecure, `Complexity.TuringMachine.inputCell,
      `ThreeXorsKeyExchange.AnyStretch] do
    let parent := reach env [start]
    if !parent.contains target then
      logInfo m!"{start} does not reach {target}"
    else
      let mut path := [target]
      let mut current := target
      while current != start do
        current := parent[current]!
        path := current :: path
      logInfo m!"{start} reaches it: {path}"
