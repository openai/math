module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Wave
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Initial
public import OAI.LinearAlgebra.Langlands.MatrixTape.Defs
import all OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.WavePair -- our own private wave_pair lemma

/-!
# Colored column correlations

Evaluate complex columns and their pairings at two inverse labels.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

open LinearAlgebra.Langlands.MatrixTape
open scoped ComplexConjugate Matrix

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}
    (d : ProbeData ι S)

def hue (g : S) (M : Blocks d.size ℂ) (p : Bool) : Shape d.size → ℂ :=
  col (d.wave p g) M

/-- Overlap squared of two column vectors. -/
def squared {α : Type} [Fintype α] (x y : α → ℂ) : ℝ :=
  Complex.normSq (star x ⬝ᵥ y)

/-- Signed projector correlation, in terms of overlaps. -/
def signed {α : Type} [Fintype α] (x y : Bool → α → ℂ) : ℝ :=
  (squared (x true) (y true) - squared (x true) (y false)) -
  (squared (x false) (y true) - squared (x false) (y false))

lemma hue_dot (g g' : S) (M N : Blocks d.size ℂ) (p q : Bool) :
    star (d.hue g M p) ⬝ᵥ d.hue g' N q =
      ∑ i, conj (d.wave p g i) * d.wave q g' i * Matrix.trace (N i * (M i)ᴴ) := by
  have he : star (d.hue g M p) = row (fun i => conj (d.wave p g i)) (star M) := by
    funext ⟨i,a,b⟩
    exact map_mul (starRingEnd ℂ) _ _
  rw [he, hue, row_dotProduct_col]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_mul_comm]; rfl

variable {d}

lemma hue_pair (hd : d.Basic) (g : S) {M : Blocks d.size ℂ}
    (unit : ∀ i, M i * (M i)ᴴ = 1) (p q : Bool) :
    star (d.hue g M p) ⬝ᵥ d.hue g M q = if p = q then 1 else 0 := by
  rw [hue_dot]
  simp only [unit, Matrix.trace_one, Fintype.card_fin]
  by_cases h : p = q
  · rw [ite_eq_left h, h]
    exact hd.wave_pair_self q g
  · rw [ite_eq_right h, show p = !q by cases p <;> cases q <;> simp_all]
    exact (hd.incidence_self g).wave q

private lemma squared_aux (x y : ℂ) :
    Complex.normSq (x/2 + y/2) - Complex.normSq (x/2 + -y/2) =
      (x * conj y).re := by
  simp [Complex.normSq_apply]
  ring

private lemma signed_aux {α : Type} [Fintype α] (u v : Bool → α → ℂ) (x y : ℂ)
    (h : ∀ p q, star (u p) ⬝ᵥ v q = x / 2 + (if p = q then 1 else -1) * y / 2) :
    signed u v = 2 * (x * conj y).re := by
  simp [signed, squared, h, -Complex.mul_re]
  linarith [squared_aux x y]

variable (d)

def collision (g g' : S) (b : d.I ⊕ d.J → ℂ) : ℂ :=
  (∑ i, conj (d.x g i) * d.x g' i * b (.inl i)) *
    conj (∑ j, conj (d.y g j) * d.y g' j * b (.inr j))

theorem signed_hue (g g' : S) (M N : Blocks d.size ℂ) :
    signed (d.hue g M) (d.hue g' N) =
      2 * (d.collision g g' (fun i => Matrix.trace (N i * (M i)ᴴ) / d.size i)).re := by
  apply signed_aux
  intro p q
  rw [hue_dot]
  exact wave_pair d p q g g' _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData
