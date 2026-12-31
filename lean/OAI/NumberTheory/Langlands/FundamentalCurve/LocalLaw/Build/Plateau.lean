module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Split
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Reading along one long axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
namespace Vec

/-- Split cost span into long axis and rest. -/
def span (w z : Vec I) (i : I) := z i * w i
def rest (w z : Vec I) (i : I) := z.linear w - span w z i

open Classical in
theorem rest_eq (w z : Vec I) (i : I) :
    rest w z i = ∑ j ∈ Finset.univ.erase i, z j * w j := by
  unfold rest span linear
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),add_sub_cancel_right]

omit [Fintype I] in
theorem span_pos (w z : Vec I) (i : I) : 0 < span w z i := mul_pos (z.pos _) (w.pos _)

theorem rest_nonneg (w z : Vec I) (i : I) : 0 ≤ rest w z i := by
  rw [rest_eq]; exact Finset.sum_nonneg fun _ _ => mul_nonneg (z.pos _).le (w.pos _).le

def fringe (w z : Vec I) (i : I) (m : ℝ) := (w.rest z i + 2*m) / w.span z i
def middle (w z : Vec I) (i : I) (m : ℝ) := Ioo (w.rest z i + m) (w.span z i - m)

theorem inside {w z : Vec I} {i : I} {m t} (ht : t ∈ w.middle z i m)
    (a b) (lo : b-a ≤ m) (hi : a ≤ m) :
    t+a ∈ Box.inside w z i b := by
  obtain ⟨h,k⟩ := ht
  change w.rest z i + b < _ ∧ _ < w.span z i
  constructor <;> linarith

end Vec

namespace Family

variable (F : Family D) (w z : Vec I) (i : I)


/-- Unit of level rank. -/
abbrev token := (F.box w).units z i

theorem token_eq : F.token w z i = (F.field w).vol / w.span z i := rfl
theorem token_pos : 0 < F.token w z i := div_pos (F.field w).pos (w.span_pos ..)

theorem plateau_base {t s} (ht : t ∈ Box.inside w z i 0)
    (hs : s ∈ Box.inside w z i 0) :
    gap ((F.cost w z).cut t) ((F.cost w z).cut s) =
      F.token w z i * max (t-s) 0 := by
  obtain ⟨μ, _, h, -⟩ := F.good.glue _ w.pos z z.pos i 0 le_rfl
    ∅ ∅ (by simp) [] [] (by simp) (by simp)
  have := h.prob
  have e := h.call _ ht _ hs
  simp only [Box.clip,Box.tests_nil,RMap.one_img, sub_zero,sup_idem] at e
  refine e.trans (congrArg (F.token w z i * ·) ?_)
  calc
    _ = ∫ _x, max (t-s) 0 ∂μ := by
      apply integral_congr_ae
      filter_upwards [h.ae] with x hx
      simp [le_antisymm hx.2 hx.1]
    _ = _ := by simp

variable {w z i}

theorem length {m} (h : w.fringe z i m < 1) :
    w.rest z i + m < w.span z i - m := by
  rw [Vec.fringe, div_lt_iff₀ (w.span_pos ..)] at h
  linarith


theorem collect {m} (h : w.fringe z i m < 1) {g : ℝ → ℝ} (nn : ∀ t, 0 ≤ g t)
    (j : Integrable g) {c} (k : ∀ t ∈ w.middle z i m, F.token w z i * c ≤ g t) :
    ((1 - w.fringe z i m) * c) * (F.field w).vol ≤ ∫ t, g t := by
  calc
    _ = ∫ _t in w.middle z i m, F.token w z i * c := by
      have v : (volume.real (w.middle z i m)) = w.span z i - m - (w.rest z i + m) := by
        simp [Measure.real,Vec.middle, ENNReal.toReal_ofReal (sub_nonneg.mpr (length h).le)]
      rw [setIntegral_const,v,smul_eq_mul,token_eq,Vec.fringe]
      have p := w.span_pos z i
      field_simp
      ring
    _ ≤ ∫ t in w.middle z i m, g t :=
      setIntegral_mono_on (integrableOn_const (by simp [Vec.middle])) j.integrableOn measurableSet_Ioo k
    _ ≤ _ := setIntegral_le_integral j (.of_forall nn)

variable {F} {x y : Flag (F.field w)}

theorem plateau_lo {m} (h : w.fringe z i m < 1) {c}
    (k : ∀ t ∈ w.middle z i m, F.token w z i * c ≤ gap (x.cut t) (y.cut t)) :
    (1 - w.fringe z i m) * c ≤ gap x y := by
  apply (mul_le_mul_iff_left₀ (F.field w).pos).mp
  rw [Flag.gap_mul]
  exact F.collect h (fun _ => gap_nonneg ..) (x.int y) k


/-- Fringe-error bound. -/
theorem plateau {m} (h : w.fringe z i m < 1) {a b} (ma : a ≤ m) (mb : -b ≤ m)
    (ba : b ≤ a) (hx : x ≤ roll a (F.cost w z)) (hy : roll b (F.cost w z) ≤ y) {c}
    (k : ∀ t ∈ w.middle z i m, gap (x.cut t) (y.cut t) = F.token w z i * c) :
    |gap x y - c| ≤ w.fringe z i m * (a-b) := by
  let u := roll a (F.cost w z)
  let v := roll b (F.cost w z)
  have hi t : gap (x.cut t) (y.cut t) ≤ gap (u.cut t) (v.cut t) :=
    (gap_mono_left (Flag.le_iff.mp hx t) _).trans (gap_anti_right (Flag.le_iff.mp hy t) _)
  have e t (ht : t ∈ w.middle z i m) :
      gap (u.cut t) (v.cut t) = F.token w z i * (a-b) := by
    unfold u v
    rw [Flag.cut_roll,Flag.cut_roll,F.plateau_base _ _ i
      (Vec.inside ht _ _ (by linarith) ma) (Vec.inside ht _ _ (by linarith) (ba.trans ma)),
      add_sub_add_left_eq_sub,max_eq_left (sub_nonneg.mpr ba)]
  have fr : 0 ≤ w.fringe z i m :=
    div_nonneg (by linarith [w.rest_nonneg z i]) (w.span_pos ..).le
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (length h)
  have cn : 0 ≤ c := nonneg_of_mul_nonneg_right
    ((gap_nonneg ..).trans_eq (k t ht)) (F.token_pos ..)

  have cb : c ≤ a-b :=
    le_of_mul_le_mul_left ((k t ht).ge.trans ((hi t).trans_eq (e t ht))) (F.token_pos ..)
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith only [plateau_lo h (fun t ht => (k t ht).ge), mul_le_mul_of_nonneg_left cb fr]
  · have est : (1 - w.fringe z i m) * ((a-b)-c) ≤ gap u v - gap x y := by
      apply (mul_le_mul_iff_left₀ (F.field w).pos).mp
      rw [sub_mul (gap u v),Flag.gap_mul,Flag.gap_mul, ← integral_sub (u.int v) (x.int y)]
      refine F.collect h (fun t => sub_nonneg.mpr (hi t)) ((u.int v).sub (x.int y)) ?_
      intro s hs
      rw [mul_sub, e s hs, k s hs]
    have g : gap u v = a-b := by
      unfold u v
      rw [gap_of_le (roll_mono ba _),rk_roll,rk_roll,add_sub_add_left_eq_sub]
    linarith only [g,est, mul_nonneg fr cn]

end Family


/-- One long axis dominates all the rest. -/
structure Long {α} (p : Filter α) (w : α → Vec I) (z : Vec I) (i : I) : Prop where
  fringe (m : ℝ) : Tendsto (fun n => (w n).fringe z i m) p (𝓝 0)

theorem Long.margin {α} {p : Filter α} {w : α → Vec I} {z : Vec I} {i : I}
    (h : Long p w z i) (m) : ∀ᶠ n in p, (w n).fringe z i m < 1 :=
  (h.fringe m).eventually (gt_mem_nhds zero_lt_one)

theorem Agree.rest {u w : Vec I} {i} (h : Agree u w i) (z) : u.rest z i = w.rest z i := by
  classical
  rw [Vec.rest_eq,Vec.rest_eq]
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]

/-- Lengthen axis on request. -/
theorem stretch (z : Vec I) (i : I) :
    ∃ w : Vec I → Vec I, (∀ v, v ≤ w v) ∧ Tendsto w atTop atTop ∧ Long atTop w z i := by
  have make (v : Vec I) : ∃ w : Vec I, v ≤ w ∧
      w.fringe z i (v i) ≤ 1 / v i := by
    let a := (v.rest z i + 2 * v i) * v i / z i
    let b := max a (v i)
    have pos : 0 < b := (v.pos i).trans_le (le_max_right ..)
    refine ⟨v.set i b pos, fun j => ?_, ?_⟩
    · by_cases h : j = i
      · rw [h,Vec.set_eq]; exact le_max_right ..
      · exact (v.agree i b pos j h).ge

    · rw [Vec.fringe, div_le_div_iff₀ (Vec.span_pos ..) (v.pos i), (v.agree i b pos).rest,
        Vec.span, Vec.set_eq,one_mul,mul_comm (z i), ← div_le_iff₀ (z.pos i)]
      exact le_max_left ..
  choose w h k using make
  refine ⟨w,h, tendsto_atTop_mono h tendsto_id, ⟨fun m => ?_⟩⟩
  have t := ((Vec.tendsto i).const_div_atTop 1)
  apply squeeze_zero_norm' _ t
  filter_upwards [(Vec.tendsto i).eventually (eventually_ge_atTop |m|)] with v hv
  refine le_trans ?_ (k v)
  rw [Real.norm_eq_abs,Vec.fringe,Vec.fringe,abs_div,abs_of_pos (Vec.span_pos ..)]
  apply div_le_div_of_nonneg_right _ (Vec.span_pos ..).le
  rw [abs_le] at hv ⊢
  constructor <;> linarith [(w v).rest_nonneg z i]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
