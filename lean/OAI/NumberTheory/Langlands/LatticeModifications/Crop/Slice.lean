module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Knife
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Regime.Band
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Slicing one charged cut

How to shift and cap the charged pair, what to display and what fee to
bill, and the pointwise comparison to an ideal coupon.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Real

def allowance (m : Micro) := (m.lg ^ 2)⁻¹

lemma allowance_pos (m : Micro) : 0 < allowance m := by unfold allowance; positivity

positivity_by Crop.allowance _ using allowance_pos

def premium (m : Micro) (s : ℝ) := (1+allowance m) * weight m s

lemma premium_pos (m : Micro) (s : ℝ) : 0 < premium m s := by unfold premium; positivity

positivity_by Crop.premium _ _ using premium_pos

lemma weight_le (m : Micro) (s : ℝ) : weight m s ≤ premium m s :=
  le_mul_of_one_le_left (by positivity) (by linarith [allowance_pos m])

variable {m : Micro} {s H R : ℝ}

def tremor (m : Micro) (s H : ℝ) := 100 * jig m H * weight m s

lemma Regime.tremor_pos (h : Regime m s H R) : 0 < tremor m s H :=
  mul_pos (mul_pos (by norm_num) h.jig_pos) (by positivity)

lemma Regime.tremor_le (h : Regime m s H R) :
    tremor m s H ≤ allowance m * H / 100 * weight m s := by
  unfold tremor
  gcongr
  growth unfold [jig,allowance] [h.massive,h.height]

lemma Regime.funded (h : Regime m s H R) :
    100 * tremor m s H ≤ premium m s * (allowance m * H) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (weight_le m s)
    (mul_nonneg (allowance_pos m).le h.height.le))
  linarith only [h.tremor_le]

lemma Regime.tail_close (h : Regime m s H R) :
    |m.leafTail s - weight m s| ≤ allowance m / 2 * weight m s :=
  h.band₀.trans (mul_le_mul_of_nonneg_right
    (by growth unfold [allowance] [h.massive]) (by positivity))

lemma Regime.rate_ok (h : Regime m s H R) :
    m.leafTail s + allowance m / 2 * weight m s ≤ premium m s := by
  unfold premium; linarith only [(abs_le.mp h.tail_close).2]

lemma Regime.insured (h : Regime m s H R) :
    2 * tremor m s H + R * m.leafTail s ≤ premium m s * R := by
  have nn := mul_pos (allowance_pos m) (weight_pos m s)
  linarith only [mul_le_mul_of_nonneg_right h.rate_ok h.r_pos.le, h.tremor_le,
    mul_pos nn h.height, mul_le_mul_of_nonneg_left h.width nn.le]

/-- A charged pair with lowering d to apply for comparisons. -/
structure Slice (Y : Type) where
  u : Y
  v : Y
  d : ℝ

namespace Slice

variable (m s R) {Y : Type} [Lattice Y] [Ranked Y] [BT Y]

def showAt (o : Y) (x : Slice Y) : Playbill Y :=
  ⟨x.u ⊓ (x.v ⊓ o) ⊔ shift o (-(2*R)), gap x.u (x.v ⊓ o) / premium m s⟩

abbrev corrected (o : Y) (x : Slice Y) := (x.showAt m s R o).lower x.d

def ideal (H k : ℝ) (E : Y) : Playbill Y :=
  ⟨shift E (-k), due m s H / premium m s⟩

def test (o : Y) (x : Slice Y) (g : Y) (a : ℝ) :=
  probe x.u x.v a (o ⊓ shift g x.d)

structure Valid (m : Micro) (s H R k : ℝ) (o E : Y) (x : Slice Y) : Prop where
  regime : Regime m s H R
  bound : x.d ∈ Set.Icc 0 k
  coupon : Coupon (4*R) (m.leafTail s) o E
  spike : Spike m s H R o E (shift x.u (k-x.d)) (shift x.v (k-x.d))

variable {m s R} {k : ℝ} {o E : Y} {x : Slice Y}

lemma ideal_cost (g : Y) :
    (ideal m s H k E).cost (premium m s) g = gap (shift E (-k)) g + due m s H := by
  simp [ideal, Playbill.cost, mul_div_cancel₀ _ (premium_pos m s).ne']

lemma Valid.probe_bound (h : Valid m s H R k o E x)
    {g} (hg : shift o (-(2*R)) ≤ g) {a} (ha : |a| ≤ jig m H) :
    |probe x.u x.v a (o ⊓ g) - (gap E (shift g (k-x.d)) + due m s H)| ≤ tremor m s H := by

  have hk := sub_nonneg.mpr h.bound.2
  rw [add_comm, ← sub_sub, probe, ← gap_shift_shift _ _ (k-x.d),
    shift_inf, shift_shift, add_comm a, ← shift_shift]
  have ho : E ≤ shift o (k-x.d) := h.coupon.top.trans (le_shift _ hk)
  have he : gap E (shift (o ⊓ g) (k-x.d)) = gap E (shift g (k-x.d)) := by
    rw [shift_inf, gap_meet, gap_eq_zero.mpr ho, inf_eq_left.mpr ho, zero_add]
  rw [← he]
  exact h.spike a _ ha ((le_inf (shift_le _ (by linarith only [h.regime.r_pos])) hg).trans
    (le_shift _ hk))

lemma Valid.test_bound (h : Valid m s H R k o E x)
    {g} (hg : shift o (-R) ≤ g) {a} (ha : |a| ≤ jig m H) :
    |x.test o g a - (ideal m s H k E).cost (premium m s) g| ≤ tremor m s H := by
  have j := h.probe_bound (((shift_mono le_rfl (by linarith only [h.regime.r_pos])).trans hg).trans
    (le_shift _ h.bound.1)) ha
  rw [ideal_cost, gap_shift_left, neg_neg]
  simpa [test] using j

lemma show_cost {g : Y} (hg : shift o (-(2*R)) ≤ g) :
    (x.showAt m s R o).cost (premium m s) g = probe x.u x.v 0 (o ⊓ g) := by
  simp only [Playbill.cost, showAt]
  rw [gap_floor _ hg, mul_div_cancel₀ _ (premium_pos m s).ne', probe, shift_zero, ← inf_assoc x.v,
    gap_meet _ _ g, add_comm]


lemma Valid.corrected_cost (h : Valid m s H R k o E x)
    {g} (hg : shift o (-R) ≤ g) :
    (x.corrected m s R o).cost (premium m s) g = x.test o g 0 := by
  simp only [corrected,Playbill.lower,Playbill.cost]
  rw [gap_shift_left, neg_neg]
  exact show_cost (((shift_mono le_rfl (by linarith only [h.regime.r_pos])).trans hg).trans
    (le_shift _ h.bound.1))

lemma Valid.close (h : Valid m s H R k o E x) :
    Close R (premium m s) (allowance m * H) o (x.corrected m s R o) (ideal m s H k E) := by
  apply Close.of_cost (premium_pos m s)
    ((mul_le_mul_of_nonneg_right (by norm_num) h.regime.tremor_pos.le).trans h.regime.funded)
  intro g hg
  rw [h.corrected_cost hg]
  exact h.test_bound hg (by rw [abs_zero]; exact h.regime.jig_pos.le)

lemma Valid.thin (h : Valid m s H R k o E x) :
    Thin R (premium m s) o (x.showAt m s R o).display := by
  have hr := h.regime.r_pos
  apply Thin.secant (x := (x.showAt m s R o).display) (sup_le (inf_le_right.trans inf_le_right)
    (shift_le _ (by linarith))) hr
  have j (t) (ht : -(2*R) ≤ t) :
      |(gap (x.showAt m s R o).display (shift o t) + premium m s * (x.showAt m s R o).fee) -
        (gap E (shift o (t+(k-x.d))) + due m s H)| ≤ tremor m s H := by
    rw [← Playbill.cost, show_cost (shift_mono le_rfl ht), ← shift_shift]
    exact h.probe_bound (shift_mono le_rfl ht) (by rw [abs_zero]; exact h.regime.jig_pos.le)
  have hk := sub_nonneg.mpr h.bound.2
  have a := (abs_le.mp (j (-R-R) (by linarith))).2
  have b := (abs_le.mp (j (-R) (by linarith))).1
  have i := h.coupon.lip
    (g := shift o (-R-R+(k-x.d))) (shift_mono le_rfl (by linarith only [hr,hk]))
    ⟨hr.le, by linarith only [hr]⟩
  rw [shift_shift, show -R-R+(k-x.d)+R = -R + (k-x.d) by ring] at i
  linarith only [a,b,i,h.regime.insured]

end Slice

variable {Y : Type} [Lattice Y] [Ranked Y] [BT Y] {o E : Y}

/-- Thinness of unlowered coupon, from ladder. -/
lemma Coupon.thin {r p : ℝ} (h : Coupon (4*R) p o E) (hr : 0 < R) (hp : p ≤ r) :
    Thin R r o E := by
  apply Thin.secant h.top hr
  rw [show -R-R = -(2*R) by ring, h.rate (by constructor <;> linarith),
    h.rate (by constructor <;> linarith)]
  linarith only [mul_le_mul_of_nonneg_left hp hr.le]

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
