module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase

/-! # Linear operations for local matching -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchOn
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X : Node k}
variable {ι τ : Type} [Finite ι] [Finite τ]
  {H : (ι → ℝ) →ₗ[ℝ] EPicR X.gd} {j : ℕ}
  {s t : Set X.space.Pt} {x y : X.K} {A B : MvPolynomial ι ℂ}

lemma mono (h : X.MatchOn H j s x A) (g : t ⊆ s) :
    X.MatchOn H j t x A :=
  fun _ u r a => h u r (fun y => g (a y))

lemma zero : X.MatchOn H j s 0 0 :=
  fun _ _ _ _ => by rw [map_zero]; exact .zero

lemma add (h : X.MatchOn H j s x A) (g : X.MatchOn H j s y B) :
    X.MatchOn H j s (x+y) (A+B) := by
  intro _ u r a
  rw [map_add]
  exact (h u r a).add (g u r a)

lemma sub (h : X.MatchOn H j s x A) (g : X.MatchOn H j s y B) :
    X.MatchOn H j s (x-y) (A-B) := by
  intro _ u r a
  rw [map_sub]
  exact (h u r a).sub (g u r a)

lemma smul (h : X.MatchOn H j s x A) (q : ℚ) :
    X.MatchOn H j s (q • x) (q • A) := by
  intro _ u r a
  rw [map_smul]
  exact (h u r a).smul _

lemma remap {K : (τ → ℝ) →ₗ[ℝ] EPicR X.gd} (h : X.MatchOn H j s x A)
    (F : (ι → ℝ) →ₗ[ℝ] (τ → ℝ)) (p : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (key : ∀ z, K (F z) = H z)
    (exp : ∀ z, p (expPart j z) = expPart j (F z)) :
    X.MatchOn K j s x (p A) :=
  fun _ u r a => (h u r a).remap F p (by simp [key]) exp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchOn
