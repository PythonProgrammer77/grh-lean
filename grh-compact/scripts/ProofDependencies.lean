import Main

/-! Trace the five exports through first-party theorem bodies, types, projections,
constructors, and recursor rules. Each TSV row gives a module, a declaration in
that module, and its directly referenced first-party constants. This diagnostic
reads the environment loaded by Lean, including its choice of shared auxiliary
lemmas. Source elaboration may also use notation, tactics and attributes. -/

open Lean in
run_cmd do
  let env ← getEnv
  let moduleFor := fun (decl : Name) => do
    let idx ← env.getModuleIdxFor? decl
    let mod ← env.header.moduleNames[idx]?
    guard ([`New, `Lib, `Main, `Statements].contains mod.getRoot)
    pure mod
  let mut todo := [`riemannHypothesis, `riemannZeta_eq_zero_re,
    `LFunction_ne_zero_of_half_lt_re, `LFunction_eq_zero_re, `LFunction_eq_zero_re_of_isPrimitive]
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  IO.FS.createDirAll ".lake/simplify"
  let out ← IO.FS.Handle.mk ".lake/simplify/term-map.tsv" .write
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    let some mod := moduleFor n | continue
    let some ci := env.find? n | throwError "Missing declaration {n}"
    seen := seen.insert n
    modules := modules.insert mod
    let mut refs := ci.getUsedConstantsAsSet
    if let .recInfo recursor := ci then
      for rule in recursor.rules do
        refs := refs.insert rule.ctor ++ rule.rhs.getUsedConstantsAsSet
    if let .inductInfo ind := ci then
      refs := refs ++ NameSet.ofList ind.all
    let deps := refs.toList.filter fun ref => (moduleFor ref).isSome
    out.putStrLn (String.intercalate "\t" ((mod :: n :: deps).map Name.toString))
    todo := deps ++ todo
  logInfo m!"Reached {seen.size} first-party constants in {modules.size} modules."
