module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stations.Schedule
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.HeightExcess
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PackRect
public import OAI.NumberTheory.Langlands.CutsPi
public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TranslateCompat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.WindowEvalSize
import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom

/-!
# Calendar inequalities

* Window gap depth-addition via grading
* Height pays all masked-window bonuses for disjoint schedules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

theorem Subrank.gap_grade {L : Type*} [Lattice L] [IsModularLattice L] (r : Subrank L)
    {x y z b c : L} (hx : x ≤ z) (hy : y ≤ z) (hy' : y ≤ b) (hc : c ≤ b) (m : L) :
    r.gap x b ≤ r.gap x (y ⊔ m) + r.gap (z ⊓ m) c := by
  apply (r.gap_triangle x (z ⊓ (y ⊔ m)) b).trans
  apply add_le_add
  · rw [gap, gap, ← inf_assoc, inf_eq_left.mpr hx]
  · rw [inf_comm, sup_inf_assoc_of_le m hy, inf_comm m, sup_comm y, gap_eq,
      sup_assoc, sup_eq_right.mpr hy', ← r.gap_eq]
    exact r.gap_mono le_rfl hc

namespace ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : R.Place} (e : v.Eval) (s : Specialization v) [s.Good]
variable (A : R.Bundle) (x y z : A.Cut)

theorem grade {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    e.gap (s.sp a c A x) (s.sp a c A (y ⊔ z)) ≤
      e.gap (s.sp b c A x) (s.sp b c A y) +
      e.gap (s.sp a b A (x ⊔ y)) (s.sp a b A z) := by
  have ha := v.isLocal_reduce a b A.obj
  have hb := v.isLocal_reduce a c A.obj
  have hc := v.isLocal_reduce b c A.obj
  rw [← s.slide_suffix_push_sp h k, ← s.slide_suffix_push_sp h k A y, e.gap_gc hb hc, Mor.pull_push,
    ← s.slide_prefix_pull_sp h k A z, ← e.gap_gc ha hb, s.slide_prefix_push_sp h k,
    (v.slide_exact h k A.obj).range]
  have m := s.sp_mono a c A
  exact (e.subrank hb).gap_grade (m le_sup_left) (m le_sup_right) (m le_sup_left)
    (m le_sup_right) _

theorem grade_add {a b : ℝ} (h : 0 ≤ a) (k : 0 ≤ b) :
    e.gap (s.sp 0 (a+b) A x) (s.sp 0 (a+b) A (y ⊔ z)) ≤
      e.gap (s.sp 0 a A x) (s.sp 0 a A y) + e.gap (s.sp 0 b A (x ⊔ y)) (s.sp 0 b A z) := by
  have w : width 0 a = width b (a+b) := by simp [width]
  rw [← e.gap_translate w, s.translate_sp, s.translate_sp]
  exact e.grade s A x y z k (le_add_of_nonneg_left h)

theorem lossPair_mono [EvalRank] {a b : ℝ} (h : a ≤ b) :
    e.lossPair s 0 a A x y ≤ e.lossPair s 0 b A x y := by
  have w : width 0 a = width (b-a) b := by simp [width]
  rw [lossPair, w, ← e.gap_translate w, s.translate_sp, s.translate_sp, ← lossPair, ← lossMap_aid, ← lossMap_aid]
  exact e.lossMap_mono _ _ _ _ _ _ _ _ (sub_nonneg.mpr h)

end ArithmeticIntersections.Arith.Place.Eval

namespace ArithmeticIntersections.Packet.Stations.Schedule
open Arith MeasureTheory

variable {R : Arith} {ι : Type} {D : Stations R ι} (f : D.Schedule)

/-- Accumulate a continuous quantity over scheduled events. -/
def accumulate (g : ∀ i, (D.place i).Eval → ℝ) : ℝ :=
  ∑ᶠ i, (D.place i).weight * (∫ e in f.event i, g i e ∂(D.place i).law)

theorem accumulate_eq (g) (t : Finset ι) (ht : ∀ i, f.event i ≠ ∅ → i ∈ t) :
    f.accumulate g = ∑ i ∈ t, (D.place i).weight *
      (∫ e in f.event i, g i e ∂(D.place i).law) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply ht
  rintro h
  exact hi (by simp [h])

variable {g h : ∀ i, (D.place i).Eval → ℝ}

private theorem cint {v : R.Place} {μ : Measure v.Eval} [IsFiniteMeasure μ]
    {g : v.Eval → ℝ} (h : Continuous g) : Integrable g μ :=
  h.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem accumulate_mono (cg : ∀ i, Continuous (g i)) (ch : ∀ i, Continuous (h i))
    (le : ∀ i e, g i e ≤ h i e) : f.accumulate g ≤ f.accumulate h := by
  have ht : ∀ i, f.event i ≠ ∅ → i ∈ f.finite.toFinset := fun i hi =>
    f.finite.mem_toFinset.mpr hi
  rw [f.accumulate_eq g _ ht, f.accumulate_eq h _ ht]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (integral_mono (cint (cg i)) (cint (ch i)) (le i)) (D.place i).weight_pos.le

theorem accumulate_add (cg : ∀ i, Continuous (g i)) (ch : ∀ i, Continuous (h i)) :
    f.accumulate (fun i e => g i e + h i e) = f.accumulate g + f.accumulate h := by
  have ht : ∀ i, f.event i ≠ ∅ → i ∈ f.finite.toFinset := fun i hi =>
    f.finite.mem_toFinset.mpr hi
  rw [f.accumulate_eq _ _ ht, f.accumulate_eq g _ ht, f.accumulate_eq h _ ht]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_add (cint (cg i)) (cint (ch i)), mul_add]

theorem accumulate_sub (cg : ∀ i, Continuous (g i)) (ch : ∀ i, Continuous (h i)) :
    f.accumulate (fun i e => g i e - h i e) = f.accumulate g - f.accumulate h := by
  have ht : ∀ i, f.event i ≠ ∅ → i ∈ f.finite.toFinset := fun i hi =>
    f.finite.mem_toFinset.mpr hi
  rw [f.accumulate_eq _ _ ht, f.accumulate_eq g _ ht, f.accumulate_eq h _ ht]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_sub (cint (cg i)) (cint (ch i)), mul_sub]

theorem accumulate_mul (g : ∀ i, (D.place i).Eval → ℝ) (c : ℝ) :
    f.accumulate (fun i e => g i e * c) = f.accumulate g * c := by
  have ht : ∀ i, f.event i ≠ ∅ → i ∈ f.finite.toFinset := fun i hi =>
    f.finite.mem_toFinset.mpr hi
  rw [f.accumulate_eq _ _ ht, f.accumulate_eq g _ ht, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const, mul_assoc]

@[simp] theorem accumulate_zero : f.accumulate (fun _ _ => 0) = 0 := by simp [accumulate]

theorem fee_eq_accumulate : f.fee = f.accumulate (fun i _ => f.time i) := by
  apply finsum_congr
  intro i
  rw [setIntegral_const, smul_eq_mul, mul_comm _ (f.time i)]
  ring

theorem fee_nonneg_acc : 0 ≤ f.fee := by
  rw [f.fee_eq_accumulate, ← f.accumulate_zero]
  exact f.accumulate_mono (fun _ => continuous_const) (fun _ => continuous_const)
    (fun i _ => f.nonneg i)

theorem fee_width (d : ℝ) :
    f.accumulate (fun i _ => width 0 (d * f.time i)) = f.fee * max d 0 := by
  rw [f.fee_eq_accumulate, ← accumulate_mul]
  congr
  funext i e
  rw [width, sub_zero, mul_comm _ (max d 0), max_mul_of_nonneg _ _ (f.nonneg i), zero_mul]

variable (A : R.Bundle) (x y z : A.Cut)

theorem gap_eq_accumulate (d : ℝ) :
    f.gap d A x y = f.accumulate fun i e =>
      let sp := (D.spec i).sp 0 (d * f.time i) A
      e.gap (sp x) (sp y) := by
  simp_rw [Place.Eval.gap_eq _ (Place.isLocal_reduce ..)]
  rfl

theorem grade_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    f.gap (a+b) A x (y ⊔ z) ≤ f.gap a A x y + f.gap b A (x ⊔ y) z := by
  rw [gap_eq_accumulate, gap_eq_accumulate, gap_eq_accumulate,
    ← accumulate_add _ (fun _ => Place.Eval.continuous_gap ..)
      (fun _ => Place.Eval.continuous_gap ..)]
  refine f.accumulate_mono (fun _ => Place.Eval.continuous_gap ..) (fun _ =>
    (Place.Eval.continuous_gap ..).add (Place.Eval.continuous_gap ..)) ?_
  intro i e
  rw [add_mul]
  exact e.grade_add _ _ _ _ _ (mul_nonneg ha (f.nonneg i)) (mul_nonneg hb (f.nonneg i))

variable {A}

def bonus (d : ℝ) (A : R.Bundle) (x y : A.Cut) : ℝ :=
  f.fee * max d 0 * Langlands.gap x y - f.gap d A x y

theorem bonus_eq (d : ℝ) :
    f.bonus d A x y = f.accumulate (fun i e => e.lossPair (D.spec i) 0 (d*f.time i) A x y) := by
  rw [bonus, gap_eq_accumulate, ← fee_width, ← accumulate_mul,
    ← accumulate_sub _ (fun _ => continuous_const) (fun _ => Place.Eval.continuous_gap ..)]
  rfl

variable [EvalRank] {κ : Type} [Fintype κ]

private theorem disjoint_sum
    (F : κ → D.Schedule) (h : Pairwise fun i j => (F i).Apart (F j))
    (u : ι → ℝ) (t : Finset ι) (ht : ∀ i j, (F j).event i ≠ ∅ → i ∈ t) :
    ∑ j, (F j).accumulate (fun i e => e.lossPair (D.spec i) 0 (u i) A x y) ≤
      ∑ i ∈ t, (D.place i).weight * (D.spec i).excess 0 (u i) A x y := by
  simp_rw [fun j g => (F j).accumulate_eq g t (fun i => ht i j)]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (D.place i).weight_pos.le
  have hi : Integrable (fun e => Place.Eval.lossPair e (D.spec i) 0 (u i) A x y) (D.place i).law :=
    cint (continuous_const.sub (Place.Eval.continuous_gap ..))
  rw [← integral_biUnion_finset _ (fun j _ => (F j).meas i)
    (fun _ _ _ _ n => h n i) (fun _ _ => hi.integrableOn)]
  apply (setIntegral_le_integral hi (Filter.Eventually.of_forall fun e => e.lossPair_nonneg ..)).trans
  simp_rw [← Place.Eval.lossMap_aid, Place.Eval.integral_lossMap, Specialization.excessMap_aid]
  exact le_rfl

theorem height_pays (n : A.Neutral) (F : κ → D.Schedule) (d : κ → ℝ)
    (h : Pairwise fun i j => (F i).Apart (F j)) :
    A.height (x ⊔ y) + A.height (x ⊓ y) +
      ENNReal.ofReal (∑ j, (F j).bonus (d j) A x y) ≤ A.height x + A.height y := by
  let u := fun i => ⨆ j, d j * (F j).time i
  let fin := Set.finite_iUnion (fun j => (F j).finite)
  apply le_trans _ (n.height_pays D.coprime D.spec fin.toFinset (fun _ => 0) u x y)
  apply add_le_add le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (disjoint_sum x y F h u _ (fun _ j e =>
    fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨j, e⟩)))
  apply Finset.sum_le_sum
  intro j _
  rw [bonus_eq]
  apply accumulate_mono _
    (fun _ => continuous_const.sub (Place.Eval.continuous_gap ..))
    (fun _ => continuous_const.sub (Place.Eval.continuous_gap ..))
  intro i e
  exact e.lossPair_mono _ _ _ _ (le_ciSup (Finite.bddAbove_range (fun j => d j * (F j).time i)) j)

end ArithmeticIntersections.Packet.Stations.Schedule
end OAI.NumberTheory.Langlands

end
end

/-!
# Scheduled array windows

We take all windows in the schedule, length integrated over events, and rank-quotient.
This works even if all events are null.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stations.Schedule

open Arith
open scoped Ac

variable {R : Arith} {ι : Type} {D : Stations R ι} (f : D.Schedule) (d : ℝ)
variable {A B C : R.Bundle} {m n : Mat}

def panes (A : R.Bundle) : PP Mat :=
  PP.pi (fun i => (D.place i).pane 0 (d*f.time i) A)

def proj (A : R.Bundle) (i : ι) :
    (f.panes d A).Hom ((D.place i).pane 0 (d*f.time i) A) :=
  RawPP.proj _ i

def lens (A : R.Bundle) (i : ι) (e : (D.place i).Eval) : (f.panes d A).Length :=
  ((e.redLen 0 (d*f.time i)).pull A.arrays).comp (f.proj d A i)

theorem cont_lens (p : (f.panes d A).pred m) (i : ι) :
    Continuous fun e => f.lens d A i e p :=
  Place.Eval.continuous_len ..

theorem lens_mono (i : ι) (e : (D.place i).Eval) :
    (f.lens d A i e).Mono := by
  intro m p q le
  exact (e.subrank ((D.place i).isLocal_reduce _ _ (A.array m).obj)).mono (le i)

def volume (A : R.Bundle) : (f.panes d A).Length where
  val p := f.accumulate (fun i e => f.lens d A i e p) / A.rank
  bot := by simp
  add u p := by
    rw [← add_div, ← accumulate_add _ (f.cont_lens d _) (f.cont_lens d _)]
    congr 2
    funext i e
    exact (f.lens d A i e).add u p

theorem volume_mono (A : R.Bundle) : (f.volume d A).Mono := by
  intro _ p q le
  exact div_le_div_of_nonneg_right
    (f.accumulate_mono (f.cont_lens d p) (f.cont_lens d q) (fun i e => f.lens_mono d i e le))
    (R.rank_nonneg _)

variable [RankQuotients.{0}]

def wall (A : R.Bundle) : RankPP Mat ℝ :=
  (f.volume_mono d A).exists_quot.choose

def project (A : R.Bundle) : RankQuot (f.volume d A) (f.wall d A) :=
  Classical.choice (f.volume_mono d A).exists_quot.choose_spec

omit [RankQuotients] in
def projectSp (A : R.Bundle) (x : A.arrayPP.pred m) : (f.panes d A).pred m :=
  fun i => (D.spec i).paneSp 0 (d*f.time i) A x

variable [EvalRank]

def paneWindow (A : R.Bundle) (h : 0 < A.rank) : (A.unitPP h).Window where
  dst := f.wall d A
  sp p := f.project d A (f.projectSp d A p)
  scale := f.fee * max d 0
  nonneg := mul_nonneg f.fee_nonneg_acc (le_max_right ..)
  sp_bot {_} := by
    rw [← (f.project d A).toHom.app_bot]
    apply congrArg
    funext i
    exact (D.spec i).ppSp_bot _ _
  sp_top {_} := by
    rw [← (f.project d A).toHom.app_top]
    apply congrArg
    funext i
    exact (D.spec i).ppSp_top _ _
  inc g := by
    intro p q le
    rw [← (f.project d A).toHom.app_map]
    apply (f.project d A).toHom.mono
    intro i
    exact ((D.spec i).arrayWindow _ _ A h).inc g le
  len {m} p := by
    rw [(f.project d A).len_app, Bundle.unitPP_len, ← mul_div_assoc, ← f.fee_width,
      ← f.accumulate_mul]
    refine congrArg (· / A.rank) (congrArg f.accumulate ?_)
    funext i e
    exact e.len_sp (D.spec i) _ _ (A.array m) p

variable (h : 0 < A.rank)

theorem gap_paneWindow (x y : (A.unitPP h).pred m) :
    (f.paneWindow d A h).gap x y = f.gap d (A.array m) x y / A.rank := by
  apply ((f.project d A).gap_app (f.projectSp d A x) (f.projectSp d A y)).trans
  let X := f.projectSp d A x
  let Y := f.projectSp d A y
  change f.accumulate (fun i e => f.lens d A i e X) / A.rank -
    f.accumulate (fun i e => f.lens d A i e (X ⊓ Y)) / A.rank = _
  erw [← sub_div, ← accumulate_sub _ (f.cont_lens d _) (f.cont_lens d _), f.gap_eq_accumulate]
  rfl

theorem bonus_paneWindow (x y : (A.unitPP h).pred m) :
    (f.paneWindow d A h).bonus x y = f.bonus d (A.array m) x y / A.rank := by
  let w := f.paneWindow d A h
  erw [bonus, sub_div, ← f.gap_paneWindow d h, Langlands.gap, mul_sub, sub_div,
    mul_div_assoc, mul_div_assoc]
  change w.bonus x y = w.scale * (A.unitPP h).len x -
    w.scale * (A.unitPP h).len (x ⊓ y) - w.gap x y
  rw [RankPP.Window.bonus, RankPP.Window.gap, RawPP.Length.gap, w.len, w.len]
  ring

theorem depth_paneWindow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (f.paneWindow a A h).Depth (f.paneWindow b A h) (f.paneWindow (a+b) A h) := by
  intro m x y z
  rw [gap_paneWindow, gap_paneWindow, gap_paneWindow, ← add_div]
  exact div_le_div_of_nonneg_right (f.grade_add (A.array m) x y z ha hb) h.le

theorem rect_paneWindow (i : IsoA (B.inB ⊗ₒ C.inB) A.inB)
    (x : B.arrayPP.pred m) (y : C.arrayPP.pred n) :
    let w := f.paneWindow d A h
    let x' := (Bundle.packL i).arrayPP x
    let y' := (Bundle.packR i).arrayPP y
    w.sp ((A.unitPP h).rect x' y') = w.dst.rect (w.sp x') (w.sp y') := by
  intro _ x' y'
  let p := f.project d A
  refine (congrArg (p.app (X := Mat.prod m n)) (a₁ := f.projectSp d A (A.arrayPP.rect x' y')) ?_).trans
    (p.toHom.app_rect (f.projectSp d A x') (f.projectSp d A y'))
  funext j
  apply ((D.spec j).paneSp_rect i _ _ x y).trans
  exact ((f.proj d A j).app_rect (f.projectSp d A x') (f.projectSp d A y')).symm

omit [RankQuotients] [EvalRank] in section

def cross (p : Port A.inB B.inB) :
    (f.panes d A).Hom (f.panes d B) :=
  RawPP.Hom.pi (fun i => ((D.place i).panePort _ _ p).comp (f.proj d A i))

theorem lens_cross (Z : R.Bundle) (u : IsoA (A.inB ⊗ₒ Z.inB) B.inB)
    (x : (f.panes d A).pred m) (i : ι) (e : (D.place i).Eval) :
    f.lens d B i e (f.cross d (.mk _ u) x) = f.lens d A i e x * Z.rank := by
  let v := D.place i
  let t := d*f.time i
  change e.redLen 0 t (v.paneRead (v.panePort 0 t (.mk _ u) (x i))) = _
  erw [v.panePort_apply, Mat.liftPort_mk, TensorPP.port_mk,
    RawPP.Length.map_iso_hom, e.redLen_cyl]
  rfl

theorem volume_cross (p : Port A.inB B.inB) (k : 0 < B.rank)
    (x : (f.panes d A).pred m) :
    f.volume d B (f.cross d p x) = f.volume d A x := by
  induction p with | mk Z u =>
  have he : B.rank = A.rank * Bundle.rank Z :=
    (R.rank_iso (R.gen.iso u).symm).trans (R.rank_tensor A.gen (R.gen Z))
  change f.accumulate (fun i e => f.lens d B i e _) / _ = _
  erw [funext (fun i => funext (f.lens_cross d Z u x i)), f.accumulate_mul]
  rw [he] at k ⊢
  rw [mul_div_mul_right _ _ (right_ne_zero_of_mul k.ne')]
  rfl

end

theorem compat_paneWindow (k : 0 < B.rank) (p : Port A.inB B.inB) :
    let w := f.paneWindow d A h
    let v := f.paneWindow d B k
    ∃ F : w.dst.Hom v.dst,
      (∀ {m} (x : w.dst.pred m), v.dst.len (F x) = w.dst.len x) ∧
      ∀ {m} (x : (A.unitPP h).pred m), F (w.sp x) = v.sp (p.arrayPP x) := by
  let c := f.cross d p
  let a := f.project d A
  let b := f.project d B
  have factor {m} (x y : (f.panes d A).pred m) (e : a x = a y) :
      b (c x) = b (c y) := by
    rw [b.eq_iff, RawPP.Length.dist, ← c.app_sup, ← c.app_inf,
      f.volume_cross d p k, f.volume_cross d p k]
    exact a.eq_iff.mp e
  obtain ⟨g, hg⟩ := (b.toHom.comp c).exists_descend a.toHom (fun {_} => a.surj)
    (fun _ x y => factor x y)
  refine ⟨g, ?_, ?_⟩
  · intro m y
    obtain ⟨x, rfl⟩ := a.surj y
    change (f.wall d B).len (g (a x)) = (f.wall d A).len (a x)
    rw [hg, a.len_app]
    exact (b.len_app _).trans (f.volume_cross d p k x)
  · intro m x
    change g (a (f.projectSp d A x)) = b (f.projectSp d B (p.arrayPP x))
    rw [hg]
    suffices c (f.projectSp d A x) = f.projectSp d B (p.arrayPP x) from congrArg _ this
    funext i
    exact ((D.spec i).paneSp_port _ _ p x).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stations.Schedule

end
end
