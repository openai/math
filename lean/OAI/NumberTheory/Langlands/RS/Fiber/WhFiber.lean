module

public import OAI.NumberTheory.Langlands.RS.Fiber
public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker

/-!
# Fiber Whittaker functionals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS.Fiber

variable {G : Type} [Group G] (A : Fiber G)

/-- Coefficient function. -/
def coeff (L : A.V →L[ℂ] ℂ) (x : A.V) (g : G) : ℂ :=
  L (A.act g x)

variable {n : ℕ} {K : Type} [CommRing K] [TopologicalSpace K]
  (A : Fiber (MGL n K)) (ψ : AddCharacter K)

/-- Whittaker functional on a fiber. -/
def IsWh (L : A.V →L[ℂ] ℂ) : Prop :=
  ∀ (u : MGL.unip n K) x, L (A.act u.val x) = ψ.whit u * L x

/-- Uniqueness up to scalar. -/
def WhUnique : Prop :=
  ∀ L : A.V →L[ℂ] ℂ, A.IsWh ψ L → L ≠ 0 →
    ∀ L' : A.V →L[ℂ] ℂ, A.IsWh ψ L' → ∃ c : ℂ, L' = c • L

variable {A ψ} {L : A.V →L[ℂ] ℂ}

theorem IsWh.isWhittaker (h : A.IsWh ψ L) (x) :
    ψ.IsWhittaker (A.coeff L x) := by
  intro u g
  unfold coeff
  rw [map_mul, Module.End.mul_apply, h u]

theorem IsWh.smul (h : A.IsWh ψ L) (c : ℂ) : A.IsWh ψ (c • L) := by
  intro u x
  rw [smul_apply, h u, smul_apply,
    smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem WhUnique.eq_mul (h : A.WhUnique ψ) (hL : A.IsWh ψ L)
    {y : A.V} (hy : L y = 1) {L' : A.V →L[ℂ] ℂ} (hL' : A.IsWh ψ L') (x) :
    L' x = L' y * L x := by
  have hn : L ≠ 0 := by
    intro e
    exact zero_ne_one (by simpa only [e, zero_apply] using hy : (0 : ℂ) = 1)
  obtain ⟨c, rfl⟩ := h L hL hn L' hL'
  simp only [smul_apply, hy, smul_eq_mul, mul_one]

end OAI.NumberTheory.Langlands.RS.Fiber
