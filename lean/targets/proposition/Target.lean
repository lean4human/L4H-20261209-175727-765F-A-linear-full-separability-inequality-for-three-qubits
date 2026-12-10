import Mathlib

/-- Computational-basis words of `n` qubits; coordinate `0` is the first qubit. -/
abbrev QWord (n : ℕ) := Fin n → Fin 2

/-- Pure product vector `u 0 ⊗ u 1 ⊗ ⋯ ⊗ u (n-1)`. -/
def productVec {n : ℕ} (u : Fin n → Fin 2 → ℂ) : QWord n → ℂ :=
  fun i => ∏ k, u k (i k)

/-- Rank-one projector `|ψ⟩⟨ψ|`. -/
def projOf {ι : Type} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- The note: `𝒮_n` is the convex hull of pure `n`-qubit product projectors. -/
def fullySep (n : ℕ) : Set (Matrix (QWord n) (QWord n) ℂ) :=
  convexHull ℝ {σ | ∃ u : Fin n → Fin 2 → ℂ,
    (∀ k, ∑ j, Complex.normSq (u k j) = 1) ∧ σ = projOf (productVec u)}

/-- `p_{xyz} = σ_{xyz,xyz}` (real part). -/
noncomputable def pop (σ : Matrix (QWord 3) (QWord 3) ℂ) (x y z : Fin 2) : ℝ :=
  (σ ![x, y, z] ![x, y, z]).re

/-- Eq. (witness). -/
def wishpool_target_prop : Prop :=
  ∀ σ ∈ fullySep 3,
    (σ ![0, 0, 0] ![1, 1, 1]).re ≤
      (1 / 5 : ℝ) * (pop σ 0 0 1 / 6 + 3 * pop σ 1 1 0 / 2) +
      (4 / 5 : ℝ) * (pop σ 0 0 0 / 12 + pop σ 0 1 1 / 12 +
        3 * pop σ 1 0 1 / 4 + 3 * pop σ 1 1 0 / 4)
