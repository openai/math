module

public import OAI.NumberTheory.RankCircuits.Bose.Row
public import OAI.NumberTheory.RankCircuits.Bose.Unit

/-! # The scalar model -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Chip

open Polynomial

namespace Device
variable [CommRing A] [Algebra K A]

abbrev modelDevice (A : Type) [CommRing A] (r : Pair S) (F : Finset (Pair S)) :
    Device S A :=
  (bundle F Polynomial.X).row r

omit [Algebra K A] in
lemma model_val (r : Pair S) (F : Finset (Pair S)) (d : F → ℕ) (e : ℕ) :
    (modelDevice A r F).val (d,e) = if ∑ p, d p = e then 1 else 0 := by
  simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow, eq_comm]

end Device

open Device

/-- Scalar Bose price: supplying copies of a row variable. -/
def model (r : Pair S) (F : Finset (Pair S)) : EReal :=
  (modelDevice K r F).price P

variable [CommRing A] [Algebra K A]

lemma model_scalar (r : Pair S) (F : Finset (Pair S)) :
    Scalar P (modelDevice A r F) (model P r F) := by
  refine (scalar_map P (modelDevice K r F)).same
    (same_equiv (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl))
  rintro ⟨d,e⟩
  simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow]

lemma model_mono (r : Pair S) {F G : Finset (Pair S)} (h : F ⊆ G) :
    model P r F ≤ model P r G :=
  ((bundle_mono h).row r).price

lemma model_fit (r : Pair S) {F G : Finset (Pair S)}
    (h : ∀ p ∈ F, ∃ q ∈ G, Pair.Fits p q) :
    model P r F ≤ model P r G :=
  ((bundle_fit h).row r).price

lemma model_insert (r : Pair S) (F : Finset (Pair S)) :
    model P r (insert r F) = model P r F := by
  rw [← Finset.union_singleton]
  unfold model
  refine Same.price (Same.trans ?_ (row_tap r (bundle F Polynomial.X)))
  exact ((bundle_union ..).trans ((Same.refl _).prod (bundle_singleton ..))).row _

/-- Layout with positive tap legs and one row leg. -/
abbrev modelLayout {I : Type} (row : S) (site : I → S) :
    Layout S ((I → ℕ) × ℕ) :=
  (Layout.pi fun i => .atom (site i) ℕ).prod (.atom row ℕ)

lemma model_index {I : Type} [Fintype I] (r : Pair S) (F : Finset (Pair S)) (p : I → Pair S)
    (h : ∀ q, q ∈ F ↔ ∃ i, p i = q) :
    model P r F = P.sector (modelLayout r.site (fun i => (p i).site))
      (fun (d,e) => ∑ i, (p i).score * d i - r.score * e)
      (fun (d,e) => if ∑ i, d i = e then 1 else 0) := by
  unfold model
  rw [show modelDevice K r F = row r (bundle F Polynomial.X) from rfl]
  rw [((bundle_index P F (Polynomial.X : K[X]) p h).row r).price]
  unfold price
  refine P.sector_equiv (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl)
  rintro ⟨d,e⟩
  simp [Finset.prod_pow_eq_pow_sum, coeff_X_pow, eq_comm]
