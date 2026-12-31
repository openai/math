module

public import OAI.Geometry.Langlands.RelativeDisplacement
public import Mathlib.MeasureTheory.Group.Convolution
public import OAI.Probability.Langlands.Call

/-!
## Positive displacement subrank

We use the elementary Weyl inequality via the triangle inequality
for directed rank (mass of strictly positive displacements). No
coupling of measures is required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open Geometry.Langlands Probability.Langlands

open _root_.MeasureTheory Set Filter
open scoped Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

def profit (x y : X) : ℝ := (displacement y x).real (Ioi 0)

def slice (x y : X) (t : ℝ) := gap x y - gap x (shift y t)

theorem slice_zero {x y : X} (h : x ≤ y) {t : ℝ} (ht : 0 ≤ t) : slice x y t = 0 := by
  rw [slice, gap_eq_zero.mpr h, gap_eq_zero.mpr (h.trans (le_shift y ht)), sub_self]

omit [BT X] in
theorem gap_sup (x z y : X) : gap (x ⊔ z) y = gap x (z ⊔ y) + gap z y := by
  rw [gap_eq, gap_eq, gap_eq, sup_assoc]
  ring

variable {t : ℝ}

theorem slice_mono (ht : 0 ≤ t) {z x : X} (h : z ≤ x) (y : X) :
    slice z y t ≤ slice x y t := by
  have := gap_anti_right (sup_le_sup_left (le_shift y ht) z) x
  rw [← sup_eq_left.mpr h]
  rw [slice, slice, gap_sup, gap_sup]
  linarith

theorem slice_anti (ht : 0 ≤ t) {z y : X} (h : z ≤ y) (x : X) :
    slice x y t ≤ slice x z t := by
  rw [slice, slice, gap_shift_right, gap_shift_right]
  let w := shift x (-t)
  have wx : x ⊔ w = x := sup_eq_left.mpr (shift_le x (neg_nonpos.mpr ht))
  have step (u : X) : gap x u - gap w u = gap x (w ⊔ u) := by
    rw [sub_eq_iff_eq_add, ← gap_sup, wx]
  rw [step, step]
  exact gap_anti_right (sup_le_sup_left h w) _

theorem slice_sup_triangle (x z y : X) (ht : 0 ≤ t) :
    slice (x ⊔ z) y t ≤ slice x z t + slice z y t := by
  refine le_trans ?_ (add_le_add_left (slice_anti ht (show z ≤ z ⊔ y from le_sup_left) x) _)
  rw [slice, slice, slice, gap_sup, gap_sup, shift_sup]
  have := gap_anti_right (sup_le_sup_right (le_shift z ht) (shift y t)) x
  linarith

theorem tendsto_slice (x y : X) :
    Tendsto (fun t => slice x y t / t) (𝓝[>] (0 : ℝ)) (𝓝 (profit x y)) := by
  have d := ((callSecants_callPayoff (integrable_displacement y x)).right 0)
  have e := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp d
  simpa only [slope_def_field, callPayoff_displacement, sub_zero, shift_zero, neg_div', neg_sub,
    neg_neg, profit, slice] using e.neg

theorem profit_nonneg (x y : X) : 0 ≤ profit x y := measureReal_nonneg

theorem profit_zero {x y : X} (h : x ≤ y) : profit x y = 0 := by
  refine tendsto_nhds_unique (tendsto_slice x y) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [slice_zero h ht.le, zero_div]

theorem profit_mono {x z : X} (h : x ≤ z) (y : X) : profit x y ≤ profit z y := by
  refine le_of_tendsto_of_tendsto (tendsto_slice ..) (tendsto_slice ..) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact div_le_div_of_nonneg_right (slice_mono ht.le h y) ht.le

theorem profit_anti {z y : X} (h : z ≤ y) (x : X) : profit x y ≤ profit x z := by
  refine le_of_tendsto_of_tendsto (tendsto_slice ..) (tendsto_slice ..) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact div_le_div_of_nonneg_right (slice_anti ht.le h x) ht.le

theorem profit_sup_triangle (x z y : X) :
    profit (x ⊔ z) y ≤ profit x z + profit z y := by
  refine le_of_tendsto_of_tendsto (tendsto_slice ..)
    ((tendsto_slice ..).add (tendsto_slice ..)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (slice_sup_triangle _ _ _ ht.le) ht.le

theorem profit_triangle (x z y : X) : profit x y ≤ profit x z + profit z y :=
  (profit_mono le_sup_left _).trans (profit_sup_triangle ..)

theorem profit_sup (x z y : X) : profit (x ⊔ z) y ≤ profit x y + profit z y := by
  refine (profit_mono (sup_le_sup_left (le_sup_left (a := z) (b := y)) x) y).trans ?_
  have h := profit_sup_triangle z y y
  rw [profit_zero le_rfl, add_zero] at h
  exact (profit_sup_triangle ..).trans (add_le_add (profit_anti le_sup_right _) h)

theorem profit_inf_right (o x : X) : profit o (x ⊓ o) = profit o x := by
  refine tendsto_nhds_unique (tendsto_slice o (x ⊓ o)) ((tendsto_slice o x).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [slice, slice, shift_inf]
  simp only [gap, ← inf_assoc, inf_of_le_left ((inf_le_left (b := shift x t)).trans (le_shift o ht.le)),
    inf_of_le_left (inf_le_left (a := o) (b := x))]

def face (x o : X) : ℝ := (displacement o x).real (Ici 0)

theorem face_eq (x o : X) : face x o = BT.mass X - profit o x := by
  unfold face profit
  rw [← displacement_univ o x, ← map_neg_displacement o x,
    map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  have e : (fun a : ℝ => -a) ⁻¹' Ioi 0 = (Ici 0)ᶜ := by ext; simp
  rw [e, measureReal_compl measurableSet_Ici, sub_sub_cancel]

theorem face_ge (o x : X) {z} (hz : x ⊓ o ≤ z) :
    profit x o ≤ face z o := by
  calc
    _ ≤ face x o := measureReal_mono Ioi_subset_Ici_self
    _ = face (x ⊓ o) o := by rw [face_eq, face_eq, profit_inf_right]
    _ ≤ _ := by
      rw [face_eq, face_eq]
      exact sub_le_sub_left (profit_anti hz _) _

theorem profit_shift (x y : X) (a b : ℝ) :
    profit (shift x a) (shift y b) = (displacement y x).real (Ioi (b - a)) := by
  rw [profit, displacement_shift_shift,
    map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext w
  simp only [mem_preimage, mem_Ioi]
  constructor <;> intro h <;> linarith

def ceil (x o : X) (H : ℝ) : ℝ := (displacement o x).real (Ioi (-H))

theorem ceil_eq (x o : X) (H : ℝ) : ceil x o H = profit x (shift o (-H)) := by
  simpa [ceil] using (profit_shift x o 0 (-H)).symm

/-- The manuscript finite tail, input already shifted by duration × threshold. -/
def clip (o x : X) (b : ℝ) := shift o (-b) ⊔ (x ⊓ o)

theorem clip_le (o x : X) {b : ℝ} (hb : 0 ≤ b) : clip o x b ≤ o :=
  sup_le (shift_le _ (neg_nonpos.mpr hb)) inf_le_right

theorem face_clip (o x : X) (b : ℝ) :
    profit x o ≤ face (clip o x b) o :=
  face_ge _ _ le_sup_right

/-- Upper bound on tail mass for *both* rectangles at once.
We will use this with x from the finite trajectory and y from
its straightening. -/
theorem ceil_clip_sup (o x y : X) {b H slack : ℝ} (hb : H ≤ b) (hs : 0 ≤ slack) :
    ceil (clip o x b ⊔ clip o y b) o H ≤
      (displacement y x).real (Ioi slack) +
      (displacement o y).real (Ioi (-H - slack)) := by
  have h : clip o x b ⊔ clip o y b ≤ (x ⊔ shift y slack) ⊔ shift o (-b) :=
    sup_le (sup_le le_sup_right (inf_le_left.trans (le_sup_left.trans le_sup_left)))
      (sup_le le_sup_right (inf_le_left.trans
        ((le_shift y hs).trans (le_sup_right.trans le_sup_left))))
  rw [ceil_eq]
  refine (profit_mono h _).trans ((profit_sup ..).trans ?_)
  rw [profit_zero (shift_mono_right o (neg_le_neg hb)), add_zero]
  refine (profit_sup_triangle ..).trans ?_
  rw [profit_shift y, ← sub_zero slack, ← profit_shift x, shift_zero, sub_zero]

/-- Prefix lattice for price h (gain itself is obtained by `gap`). -/
def packet (o x : X) (h : ℝ) := shift x h ⊔ o

theorem gap_packet (o x : X) (h : ℝ) : gap (packet o x h) o =
    callPayoff (displacement o x) (-h) := by
  rw [packet, gap_sup, sup_idem, gap_self, add_zero, callPayoff_displacement, gap_shift_left]

theorem packet_bounds {o x : X} (hx : x ≤ o) {h H : ℝ} (hn : 0 ≤ h) (hH : h ≤ H) :
    face x o * h ≤ gap (packet o x h) o ∧
    gap (packet o x h) o ≤ ceil x o H * h := by
  rw [gap_packet]
  have eq : callPayoff (displacement o x) 0 = 0 := by
    rw [callPayoff_displacement, shift_zero, gap_eq_zero.mpr hx]
  rcases hn.eq_or_lt with he|hn
  · simp [← he, eq]
  have lt := neg_neg_of_pos hn
  have s := callSecants_callPayoff (integrable_displacement o x)
  have lo := s.upper_closed lt
  have up := (s lt).1
  rw [eq, zero_sub, neg_mul] at lo up
  simp only [zero_sub, neg_neg, neg_le_neg_iff] at lo up
  exact ⟨lo, up.trans (mul_le_mul_of_nonneg_right
    (measureReal_mono (Ioi_subset_Ioi (neg_le_neg hH))) hn.le)⟩

variable {Y Z : Type*} [Lattice Y] [Ranked Y] [BT Y]
  [Lattice Z] [Ranked Z] [BT Z]
variable {x o : X} {y p : Y} {z q : Z}

theorem face_tensor
    (conv : displacement q z = displacement o x ∗ displacement p y) :
    face x o * face y p ≤ face z q := by
  unfold face Measure.real
  rw [conv, Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Ici,
    ← ENNReal.toReal_mul, ← Measure.prod_prod]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun w hw =>
    show 0 ≤ w.1 + w.2 from add_nonneg hw.1 hw.2)

theorem ceil_tensor (hx : x ≤ o) (hy : y ≤ p)
    (conv : displacement q z = displacement o x ∗ displacement p y) (H : ℝ) :
    ceil z q H ≤ ceil x o H * ceil y p H := by
  unfold ceil Measure.real
  rw [conv, Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Ioi,
    ← ENNReal.toReal_mul, ← Measure.prod_prod]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have a : ∀ᵐ t ∂displacement o x, t ≤ 0 := by rwa [ae_displacement_le, shift_zero]
  have b : ∀ᵐ t ∂displacement p y, t ≤ 0 := by rwa [ae_displacement_le, shift_zero]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a, Measure.quasiMeasurePreserving_snd.ae b]
    with t s u
  intro (v : -H < t.1 + t.2)
  exact ⟨v.trans_le (add_le_of_nonpos_right u), v.trans_le (add_le_of_nonpos_left s)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
