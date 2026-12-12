module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.ShearOrder
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Limit

/-!
# Triangular changes

Following *Arithmetic estimates* (§E8, §G.1);  API allows varying coefficients,
bounded or even sub-power.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates Matrix
open scoped Alphabet

namespace FullBand

section

variable [Digit] [Arena.Facts] {α : Type}

class ScalarRules (B : Batch α) (t : Therm) (I : Type) [Finite I] : Prop where
  real {a : ComplexBand B t I} : a.Maxwell → a.RMaxwell
  D_dial {a : FullBand B t I} : a.RMaxwell → ∀ s v,
    (a.dial s).D (a.dial v) =
      algebraMap ℝ _ (Nat.card I * t.width) * max (B.eval v - B.eval s) 0
  real_scalar [DecidableEq I] {a : FullBand B t I} :
    a.RMaxwell → ∀ z : α → ℝ, (∀ᶠ i in B.U, z i ≠ 0) →
      a.act (fun i => z i • 1) = a.dial fun i => Real.log ‖z i‖
  complex_scalar [DecidableEq I] {a : ComplexBand B t I} :
    a.Maxwell → ∀ z : α → ℂ, (∀ᶠ i in B.U, z i ≠ 0) →
      a.label (fun i => z i • 1) = a.dial fun i => Real.log ‖z i‖
  dial_zero (a : FullBand B t I) : a.dial 0 = a

end

class Scalars : Prop extends Numeric where
  scalar [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm) (I : Type) [Finite I] :
    ScalarRules B t I

attribute [instance] Scalars.scalar

namespace RMaxwell
export ScalarRules (D_dial real_scalar)
end RMaxwell

namespace Maxwell
export ScalarRules (real complex_scalar)
end Maxwell

variable [Digit] [Scalars] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
variable {I : Type}

section

variable [Finite I] {a : FullBand B t I} {s v : α → ℝ}

lemma RMaxwell.dial_anti (h : a.RMaxwell) (le : B.eval s ≤ B.eval v) :
    a.dial v ≤ a.dial s := by
  rw [le_iff, h.D_dial, max_eq_right (sub_nonpos.mpr le), mul_zero]

lemma RMaxwell.dial_eq (h : a.RMaxwell) (e : B.eval s = B.eval v) :
    a.dial s = a.dial v :=
  le_antisymm (h.dial_anti e.ge) (h.dial_anti e.le)

lemma RMaxwell.dial_le (h : a.RMaxwell) (le : 0 ≤ B.eval s) :
    a.dial s ≤ a := by
  simpa only [ScalarRules.dial_zero] using h.dial_anti (s := 0) (v := s) (by rwa [show B.eval 0 = _ from Scale.eval_zero _])

lemma RMaxwell.le_dial (h : a.RMaxwell) (le : B.eval s ≤ 0) :
    a ≤ a.dial s := by
  simpa only [ScalarRules.dial_zero] using h.dial_anti (v := 0) (s := s) (by rwa [show B.eval 0 = _ from Scale.eval_zero _])

lemma RMaxwell.dial_eq_self (h : a.RMaxwell) (e : B.eval s = 0) :
    a.dial s = a :=
  le_antisymm (h.dial_le e.ge) (h.le_dial e.le)

end

variable [Fintype I] [DecidableEq I]

lemma Maxwell.wire_scalar [StateSpace.ComplexFacts] {a : ComplexBand B t I} (h : a.Maxwell)
    (z : α → ℂ) (hne : ∀ᶠ i in B.U, z i ≠ 0) :
    a.wire (fun i => z i • 1) = a.dial fun i => -Real.log ‖z i‖ := by
  rw [wire_eq_label]
  have e (u : ℂ) : (u • (1 : Matrix I I ℂ))⁻¹ = u⁻¹ • 1 := by
    by_cases h0 : u = 0
    · simp [h0]
    · apply inv_eq_right_inv
      simp [smul_smul, h0]
  simp only [e, transpose_smul, transpose_one]
  simpa using h.complex_scalar (fun i => (z i)⁻¹) (hne.mono fun _ hi => inv_ne_zero hi)

lemma Maxwell.wire_scalar_le [StateSpace.ComplexFacts] {a : ComplexBand B t I} (h : a.Maxwell)
    (z : α → ℂ) (hne : ∀ᶠ i in B.U, z i ≠ 0) (hz : B.eval (fun i => Real.log ‖z i‖) ≤ 0) :
    a.wire (fun i => z i • 1) ≤ a := by
  rw [h.wire_scalar z hne]
  exact h.real.dial_le (by rw [Scale.eval_neg]; exact neg_nonneg.mpr hz)
-- elementary conjugation matrices
section
variable {F : Type} [Field F]

omit [Digit] [Scalars] [Fintype I] in
private def topScale (I : Type) [DecidableEq I] (u : F) :
    Matrix (I ⊕ I) (I ⊕ I) F :=
  Matrix.fromBlocks (u • 1) 0 0 1

omit [Digit] [Scalars]

private lemma intertwine (u r : F) :
    topScale I u * blockLower I (r * u) = blockLower I r * topScale I u := by
  simp [blockLower, topScale, fromBlocks_multiply, smul_smul, mul_comm]

private lemma unit_scalar {u : F} (h : u ≠ 0) :
    IsUnit (u • (1 : Matrix I I F)) := by
  simp [isUnit_iff_isUnit_det, h]

private lemma unit_topScale {u : F} (h : u ≠ 0) : IsUnit (topScale I u) := by
  simp [topScale, isUnit_iff_isUnit_det, h]

end

omit [Digit] [Scalars] in
private lemma transport
    {F : Type} {X : Type*} [Field F] {U : Ultrafilter α}
    (f : (α → Matrix (I ⊕ I) (I ⊕ I) F) → X → X)
    (inj : ∀ {g}, (∀ᶠ i in U, IsUnit (g i)) → Function.Injective (f g))
    (mul : ∀ {g h}, (∀ᶠ i in U, IsUnit (g i)) → (∀ᶠ i in U, IsUnit (h i)) →
      ∀ x, f (g*h) x = f g (f h x))
    (r : F) (u : α → F) (hu : ∀ᶠ i in U, u i ≠ 0) (x : X) :
    f (fun i => blockLower I (r * u i)) x = x ↔
      let y := f (fun i => topScale I (u i)) x
      f (fun _ => blockLower I r) y = y := by
  let g := fun i => topScale I (u i)
  let l := fun _ : α => blockLower I r
  let m := fun i => blockLower I (r * u i)
  have gl : ∀ᶠ i in U, IsUnit (l i) := Eventually.of_forall fun _ => isUnit_blockLower _ _
  have gm : ∀ᶠ i in U, IsUnit (m i) := Eventually.of_forall fun _ => isUnit_blockLower _ _
  have gg : ∀ᶠ i in U, IsUnit (g i) := hu.mono fun _ => unit_topScale
  have eq : g * m = l * g := funext fun _ => intertwine ..
  rw [← (inj gg).eq_iff, ← mul gg gm, eq, mul gl gg]

variable [StateSpace.ActBlockLaw]

lemma act_blockLower_scalar_iff (a b : FullBand B t I)
    (z : α → ℝ) (hz : ∀ᶠ i in B.U, z i ≠ 0) :
    (a.tensor b).act (fun i => blockLower I (z i)) = a.tensor b ↔
      b ≤ a.act (fun i => (-z i) • 1) := by
  let u := fun i => -z i
  have h : ∀ᶠ i in B.U, u i ≠ 0 := hz.mono fun _ => neg_ne_zero.mpr
  have f : (a.tensor b).act (fun i => topScale I (u i)) =
      (a.act (fun i => u i • 1)).tensor (b.act 1) :=
    act_tensor (h.mono fun _ => unit_scalar) (h := 1) (Eventually.of_forall fun _ => isUnit_one) a b
  have t := transport act (fun g => (actIso g).injective) act_mul (-1) u h (a.tensor b)
  rw [f] at t
  simpa only [act_blockLower_iff, act_one, u, neg_mul_neg, one_mul] using t

lemma RMaxwell.act_blockLower {a b : FullBand B t I} (ha : a.RMaxwell) (le : b ≤ a)
    (z : α → ℝ) (hz : B.eval (fun i => Real.log ‖z i‖) ≤ 0) :
    (a.tensor b).act (fun i => blockLower I (z i)) = a.tensor b := by
  by_cases h : ∀ᶠ i in B.U, z i = 0
  · exact (act_congr (g := 1) (Eventually.of_forall fun _ => isUnit_one)
      (h.mono fun i hi => by simp [hi, blockLower_zero]) _).trans (act_one _)
  have n := Ultrafilter.eventually_not.mpr h
  rw [act_blockLower_scalar_iff _ _ _ n, ha.real_scalar _ (n.mono fun _ => neg_ne_zero.mpr)]
  exact le.trans (ha.le_dial (by simpa using hz))

variable [StateSpace.ComplexFacts]

lemma label_blockLower_scalar_iff (a b : ComplexBand B t I)
    (z : α → ℂ) (hz : ∀ᶠ i in B.U, z i ≠ 0) :
    (a.ctensor b).label (fun i => blockLower I (z i)) = a.ctensor b ↔
      b ≤ a.label (fun i => (-z i) • 1) := by
  let u := fun i => -z i
  have h : ∀ᶠ i in B.U, u i ≠ 0 := hz.mono fun _ => neg_ne_zero.mpr
  have f : (a.ctensor b).label (fun i => topScale I (u i)) =
      (a.label (fun i => u i • 1)).ctensor (b.label 1) :=
    label_ctensor (h.mono fun _ => unit_scalar) (h := 1) (Eventually.of_forall fun _ => isUnit_one) a b
  have t := transport label (fun g => (labelIso g).injective) label_mul (-1) u h (a.ctensor b)
  rw [f] at t
  simpa only [label_blockLower_iff, label_one, u, neg_mul_neg, one_mul] using t

lemma wire_blockLower_scalar_iff (a b : ComplexBand B t I)
    (z : α → ℂ) (hz : ∀ᶠ i in B.U, z i ≠ 0) :
    (a.ctensor b).wire (fun i => blockLower I (z i)) = a.ctensor b ↔
      a.wire (fun i => (z i) • 1) ≤ b := by
  let u := fun i => z i
  have h : ∀ᶠ i in B.U, u i ≠ 0 := hz
  have f : (a.ctensor b).wire (fun i => topScale I (u i)) =
      (a.wire (fun i => u i • 1)).ctensor (b.wire 1) :=
    wire_ctensor (h.mono fun _ => unit_scalar) (h := 1) (Eventually.of_forall fun _ => isUnit_one) a b
  have t := transport wire (fun g => (wireIso g).injective) wire_mul (1) u h (a.ctensor b)
  rw [f] at t
  simpa only [wire_blockLower_iff, wire_one, u, one_mul] using t

lemma Maxwell.label_blockLower {a b : ComplexBand B t I} (ha : a.Maxwell) (le : b ≤ a)
    (z : α → ℂ) (hz : B.eval (fun i => Real.log ‖z i‖) ≤ 0) :
    (a.ctensor b).label (fun i => blockLower I (z i)) = a.ctensor b := by
  by_cases h : ∀ᶠ i in B.U, z i = 0
  · exact (label_congr (g := 1) (Eventually.of_forall fun _ => isUnit_one)
      (h.mono fun i hi => by simp [hi, blockLower_zero]) _).trans (label_one _)
  have n := Ultrafilter.eventually_not.mpr h
  rw [label_blockLower_scalar_iff _ _ _ n, ha.complex_scalar _ (n.mono fun _ => neg_ne_zero.mpr)]
  exact le.trans (ha.real.le_dial (by simpa using hz))

lemma Maxwell.wire_blockLower {a b : ComplexBand B t I} (ha : a.Maxwell) (le : a ≤ b)
    (z : α → ℂ) (hz : B.eval (fun i => Real.log ‖z i‖) ≤ 0) :
    (a.ctensor b).wire (fun i => blockLower I (z i)) = a.ctensor b := by
  by_cases h : ∀ᶠ i in B.U, z i = 0
  · exact (wire_congr (g := 1) (Eventually.of_forall fun _ => isUnit_one)
      (h.mono fun i hi => by simp [hi, blockLower_zero]) _).trans (wire_one _)
  have n := Ultrafilter.eventually_not.mpr h
  rw [wire_blockLower_scalar_iff _ _ _ n]
  exact (ha.wire_scalar_le z n hz).trans le

end FullBand

end OAI.NumberTheory.Transcendence.PeriodBounds
