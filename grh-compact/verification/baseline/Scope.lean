import Statements

example : RiemannHypothesis = RiemannZetaZerosOnLine := rfl
example : DirichletLNonvanishingRightOfHalf =
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      (1 / 2 : ℝ) < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0) := rfl
example : DirichletLZerosOnLine =
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      (0 : ℝ) < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = (1 / 2 : ℝ)) := rfl
example : PrimitiveDirichletLZerosOnLine =
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.conductor = N →
      ∀ s : ℂ, (0 : ℝ) < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = (1 / 2 : ℝ)) := rfl
