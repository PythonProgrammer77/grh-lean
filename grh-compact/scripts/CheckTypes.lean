import Main

open Lean in
run_cmd do
  let env ← getEnv
  for (name, expected) in [
      (`riemannHypothesis, `RiemannHypothesis),
      (`riemannZeta_eq_zero_re, `RiemannZetaZerosOnLine),
      (`LFunction_ne_zero_of_half_lt_re, `DirichletLNonvanishingRightOfHalf),
      (`LFunction_eq_zero_re, `DirichletLZerosOnLine),
      (`LFunction_eq_zero_re_of_isPrimitive, `PrimitiveDirichletLZerosOnLine)] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    unless info.levelParams.isEmpty && info.type == mkConst expected do
      throwError "Unexpected type for {name}: {info.type}"
    logInfo m!"{name} : {expected}"

-- Compare the two independently stated zeta propositions definitionally.
example : RiemannHypothesis = RiemannZetaZerosOnLine := rfl
