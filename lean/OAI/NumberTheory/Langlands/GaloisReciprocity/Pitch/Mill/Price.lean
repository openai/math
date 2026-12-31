module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Source
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Large
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Pricing the physical dry box
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

variable {R : Arith} {E : Base} {g : Geo} {κ : Skyview g} {j : ℕ}
    {A : Alphabet} {w : ℝ} {X : Pitch.Box} {W : Window}

namespace Mill

def price (w : ℝ) (X : Pitch.Box) :=
  X.mass * X.band.lower * (w + X.age * Real.log (2 / X.band.len))

private lemma moment (j) (X : Pitch.Box) :
    (physical j X).moment ≤ 2 * (X.mass * X.band.lower) := by
  let b := physical j X
  have k : b.mass * b.band.lower = X.mass * X.band.lower := by
    rw [physical_mass,physical_band,shifted_lower]
    field_simp [(octave_pos j).ne']
  rw [← k]
  calc
    _ ≤ b.age * (b.band.upper * b.band.len) :=
      mul_le_mul_of_nonneg_left (upper_len _) b.pos.le
    _ ≤ b.age * (2 * b.band.lower * b.band.len) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (upper_le _) b.band.len_pos.le) b.pos.le
    _ = _ := by rw [Box.mass]; ring

private lemma fmt (j) (X : Pitch.Box) :
    formatCost (physical j X) = octave j * formatCost X := by
  rw [formatCost,physical_mass,physical_band,physical_age,shifted_lower,
    FBand.shift_len,formatCost]
  field_simp [(octave_pos j).ne']


namespace Valid

variable [R.Coherent] {C : ℝ} {o : Mill R E g κ j} (s : o.Valid C)
include s

theorem charge (hw : X.mass < w) {H : ℝ} (hH : 0 < H)
    (x : (day g j X).Cut A)
    (hx : (g.F.fee _).bill x ≤ ↑(H * formatCost (physical j X))) :
    (o.view A).cost w (o.dry w X x) ≤ ↑((H+2) * price w X) := by
  have i : g.F.xi x ≤ _ := le_trans (by
    rw [Surface.xi, sub_eq_add_neg]
    apply add_le_of_nonpos_right
    rw [← EReal.coe_neg, EReal.coe_nonpos, neg_nonpos]
    exact mul_nonneg (Shape.otherMass_nonneg _) (mul_nonneg (Shape.mass_nonneg _) (rk_nonneg x))) hx
  have y : Side.high.mass (g.F.occ x) ≤ 2 * (X.mass * X.band.lower) := calc
    _ ≤ Side.high.mass (shape g j X).thick :=
      Side.high.mass_mono (s.sound.occ_le x)
    _ = _ := (physical j X).moment_profile
    _ ≤ _ := moment j X
  have c : -(o.Q.T A (octave j * w)).d (o.dry w X x) ≤
      ↑(H * formatCost (physical j X) + (octave j * w) * (2 * (X.mass * X.band.lower))) := by
    unfold dry
    rw [s.spools.dry_ht A (plus hw), s.deck.ht_read (s.regular _) (fits g j hw),
      EReal.coe_add]
    exact add_le_add i (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left y (plus hw)))
  refine (mul_le_mul_of_nonneg_left c (EReal.coe_nonneg.mpr (o.view A).cpos.le)).trans ?_
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff,fmt]

  have e : price w X = X.mass * X.band.lower * w + formatCost X := by
    rw [price,formatCost]; ring
  rw [e]
  calc
    _ = H * formatCost X + 2 * (X.mass * X.band.lower * w) := by
      change (octave j)⁻¹ * _ = _
      field_simp [(octave_pos j).ne']
    _ ≤ _ := by
      have p := mul_pos hH (mul_pos (mul_pos X.mass_pos X.band.lower_pos) (X.mass_pos.trans hw))
      linarith [formatCost_pos X]

theorem static_charge (hw : X.mass < w) (hC : 0 < C) (d : g.S.Cut A) :
    (o.view A).cost w (o.dry w X ((day g j X).st d)) ≤ ↑((C+2) * price w X) := by
  apply s.charge hw hC
  change (g.F.fee _).bill ((g.F.slot (shape g j X)).st d) ≤ _
  rw [Fee.bill_st,s.sound.fee_total (s.regular _),EReal.coe_le_coe_iff]
  refine le_trans ?_ (s.energy _)
  exact mul_le_of_le_one_left (Shape.energy_nonneg _)
    ((rk_mono le_top).trans (by simp))

end Valid
end Mill
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
