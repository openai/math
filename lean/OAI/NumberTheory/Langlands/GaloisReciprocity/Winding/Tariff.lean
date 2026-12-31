module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.MatrixCost
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandRate

/-!
# Band tariff for scalar slots

A small record of scalar pricing facts needed for winding. Used only
strictly within mass capacity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price

variable {R : Arith} {K : GField}

/-- Real-valued height of a scalar slot. -/
def bill (X : R.Bundle) (P : Profile K.G → X.Cut) {L : ℝ} (I : FBand L) (a : K.G → ℝ) : ℝ :=
  (X.height (P (coat I a))).toReal

structure Tariff (X : R.Bundle) (r w : ℝ) (P : Profile K.G → X.Cut) : Prop where
  finite {L : ℝ} (I : FBand L) (a : K.G → ℝ) (hw : (coat I a).mass < w) :
    X.height (P (coat I a)) ≠ ⊤
  matrix {L : ℝ} (I : FBand L) (c : K.G → ℝ) (hw : (coat I c).mass < w) :
    MatrixCost (bill X P I) c (r * w * (I.moment / Nat.card K.G))
  single {L : ℝ} (I : FBand L) (hI : I.len ≤ Real.log 2)
    (β : K.G) {a : ℝ} (ha : 0 ≤ a) (hw : (stamp I β a).mass < w) :
    (X.height (P (stamp I β a))).toReal =
      r * (I.moment / Nat.card K.G) * (w * a + bandRate K I.len * a^2)

variable {L : ℝ}

lemma coat_single_swapIn (I : FBand L) (a : K.G → ℝ) (β : K.G) :
    coat I (swapIn 0 a {β}) = stamp I β (a β) := by
  classical
  have e : swapIn 0 a {β} = Pi.single β (a β) := by
    funext γ; by_cases h : γ = β <;> simp [swapIn, h]
  rw [e, coat_single]

lemma stamp_le_coat (I : FBand L) (a : K.G → ℝ) (β : K.G) :
    stamp I β (a β) ≤ coat I a :=
  Finset.single_le_sum (f := stamps I a) (fun _ _ => bot_le) (Finset.mem_univ β)

lemma coat_moment_of_nonneg (I : FBand L) {a : K.G → ℝ} (ha : 0 ≤ a) :
    (coat I a).moment = I.moment / Nat.card K.G * ∑ β, a β := by
  rw [coat_moment]
  congr 1
  exact Finset.sum_congr rfl fun β _ => max_eq_left (ha β)

lemma Tariff.singles {X : R.Bundle} {r w : ℝ} {P : Profile K.G → X.Cut}
    (h : Tariff X r w P) (I : FBand L) (hI : I.len ≤ Real.log 2)
    {a : K.G → ℝ} (ha : 0 ≤ a) (hw : (coat I a).mass < w) :
    ∑ β, bill X P I (swapIn 0 a {β}) =
      r * w * (coat I a).moment +
        r * (I.moment / Nat.card K.G) * bandRate K I.len * ∑ β, a β ^ 2 := by
  rw [coat_moment_of_nonneg I ha, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hs := (Profile.mass_le_mass (stamp_le_coat I a β)).trans_lt hw
  rw [bill, coat_single_swapIn, h.single I hI β (ha β) hs]
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
