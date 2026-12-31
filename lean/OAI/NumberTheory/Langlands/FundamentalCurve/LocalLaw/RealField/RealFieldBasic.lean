module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealField
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.EdgeOps
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Cost field induces regular homogeneous kernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal

variable {D G : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  [Group G] [TopologicalSpace G]

namespace RealField

variable (F : RealField D G)

lemma nonneg (x y t) : 0 ≤ F.cost x y t := (abs_nonneg _).trans (F.lower ..)

lemma cost_pos (x y) {t : D} (ht : t ∈ off) : 0 < F.cost x y t := by
  have n : (F.n:ℝ) ≠ 0 := by exact_mod_cast F.pos.ne'
  refine lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ?_))) (F.lower ..)
  simp [div_eq_zero_iff,n]
  exact ht

lemma tap_nonneg (x y t) : 0 ≤ F.tap x y t :=
  inv_nonneg.mpr (pow_nonneg (F.nonneg ..) _)

lemma continuous_tap (x y) {u : D} (hu : u ∈ off) :
    ContinuousAt (fun t : G × G × D => F.tap t.1 t.2.1 t.2.2) (x,y,u) :=
  (F.continuous.continuousAt.pow _).inv₀ (pow_ne_zero _ (F.cost_pos x y hu).ne')

variable [AtInfinity D] {p q : ℝ}

lemma offset_allowed (hp : 0 < p) (hq : 0 < q) (u : D) :
    offset p q u ∈ off ↔ u ∈ allowed p q := by
  have e : scale u * q = Real.exp (time u + Real.log q) := by
    rw [Real.exp_add,Real.exp_log hq]; rfl
  have eq : p = scale u * q ↔ Real.log p = time u + Real.log q := by
    symm; rw [e,← Real.exp_eq_exp, Real.exp_log hp]
  simp [off,offset,time_mul,allowed,(realHyp D).period_eq,eq]
  constructor <;> intro h l <;> exact h (by linarith)

lemma nonneg_density (hp : 0 < p) (q : ℝ) (x y : G) (u) :
    0 ≤ F.density p q x y u :=
  mul_nonneg hp.le (F.tap_nonneg ..)

lemma continuous_density {A : Type*} [TopologicalSpace A]
    {p q : A → ℝ} {x y : A → G} {u : A → D} {a}
    (cp : Continuous p) (cq : Continuous q)
    (cx : Continuous x) (cy : Continuous y) (cu : Continuous u)
    (hp : 0 < p a) (hq : 0 < q a) (hu : u a ∈ allowed (p a) (q a)) :
    ContinuousAt (fun b => F.density (p b) (q b) (x b) (y b) (u b)) a := by
  have t : ContinuousAt (fun b => offset (p b) (q b) (u b)) a :=
    ((continuous_shift.continuousAt).comp ((cq.continuousAt.log hq.ne').sub
      (cp.continuousAt.log hp.ne'))).mul cu.continuousAt
  have k := F.continuous_tap (x a) (y a) ((offset_allowed hp hq _).mpr hu)
  exact cp.continuousAt.mul (k.tendsto.comp (cx.continuousAt.prodMk (cy.continuousAt.prodMk t)))

lemma continuousOn_density (hp : 0 < p) (hq : 0 < q) (x y : G) :
    ContinuousOn (F.density p q x y) (allowed p q) :=
  fun _ hu => (F.continuous_density continuous_const continuous_const
    continuous_const continuous_const continuous_id hp hq hu).continuousWithinAt

lemma loc (hp : 0 < p) (hq : 0 < q) (x y : G) :
    LocalOn (allowed p q) (F.kernel.S p q x y) := by
  have m := (isOpen_allowed (D:=D) p q).measurableSet
  dsimp [kernel]
  constructor
  · rw [withDensity_apply _ m.compl, Measure.restrict_restrict m.compl]
    simp
  · intro K c s
    obtain ⟨r,b⟩ := c.bddAbove_image ((F.continuousOn_density hp hq x y).mono s)
    rw [withDensity_apply _ c.measurableSet, Measure.restrict_restrict c.measurableSet,
      inter_eq_self_of_subset_left s]
    calc
      _ ≤ ∫⁻ _ in K, ENNReal.ofReal r ∂vol := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem c.measurableSet] with u hu
        exact ENNReal.ofReal_le_ofReal (b ⟨u,hu,rfl⟩)
      _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top c.measure_lt_top

lemma score (hp : 0 < p) (hq : 0 < q) {f} (hf : TestOn (allowed p q) f) (x y : G) :
    F.kernel.score p q f x y = ∫ u, F.density p q x y u * f u ∂vol := by
  have c := F.continuousOn_density hp hq x y
  have m := (isOpen_allowed (D:=D) p q).measurableSet
  dsimp [kernel,Kernel.score]
  rw [integral_withDensity_eq_integral_toReal_smul₀ ((c.aemeasurable m).ennreal_ofReal)
    (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (F.nonneg_density hp ..), smul_eq_mul]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
    rw [not_ne_iff.mp (mt hf.mem hu),mul_zero])

lemma continuous_score (hp : 0 < p) (hq : 0 < q) {f} (hf : TestOn (allowed p q) f)
    (x y : G) :
    ContinuousAt (fun v : (ℝ × ℝ) × G × G => F.kernel.score v.1.1 v.1.2 f v.2.1 v.2.2)
      ((p,q),x,y) := by
  have o : IsOpen {v : (ℝ × ℝ) × D | v.2 ∈ allowed v.1.1 v.1.2} := by
    simp [allowed,(realHyp D).period_eq]
    exact isOpen_ne_fun continuous_fst.fst
      ((continuous_scale.comp continuous_snd).mul continuous_fst.snd)
  obtain ⟨U,V,ou,-,m,s,a⟩ := generalized_tube_lemma (s := {(p,q)}) isCompact_singleton
    hf.compact o (by rintro ⟨z,u⟩ ⟨hz,hu⟩; have : z = (p,q) := hz; subst z; exact hf.support hu)
  let W : Set ((ℝ × ℝ) × G × G) := Prod.fst ⁻¹' (U ∩ (Ioi 0 ×ˢ Ioi 0))
  have t (v) (hv : v ∈ W) : tsupport f ⊆ allowed (D:=D) v.1.1 v.1.2 :=
    fun u hu => a (show (v.1,u) ∈ _ from ⟨hv.1,s hu⟩)
  let g (v : (ℝ × ℝ) × G × G) (u : D) := F.density v.1.1 v.1.2 v.2.1 v.2.2 u * f u
  have z v u (no : u ∉ tsupport f) : g v u = 0 := by
    simp [g,image_eq_zero_of_notMem_tsupport no]
  have c : ContinuousOn (Function.uncurry g) (W ×ˢ univ) := by
    rintro ⟨v,u⟩ ⟨hv,-⟩
    apply ContinuousAt.continuousWithinAt
    by_cases h : u ∈ tsupport f
    · exact (F.continuous_density continuous_fst.fst.fst continuous_fst.fst.snd
        continuous_fst.snd.fst continuous_fst.snd.snd continuous_snd hv.2.1 hv.2.2
        (t v hv h)).mul (hf.continuous.comp continuous_snd).continuousAt
    · refine (continuous_const (y := 0)).continuousAt.congr ?_
      filter_upwards [continuous_snd.continuousAt ((isClosed_tsupport f).isOpen_compl.mem_nhds h)]
        with p hp using (z _ _ hp).symm
  have ci := continuousOn_integral_of_compact_support (μ := vol) hf.compact c
    (fun _ _ _ => z _ _)
  have mem : W ∈ 𝓝 ((p,q),x,y) :=
    continuous_fst.continuousAt ((ou.inter (isOpen_Ioi.prod isOpen_Ioi)).mem_nhds
      ⟨m rfl,hp,hq⟩)
  refine (ci.continuousAt mem).congr ?_
  filter_upwards [mem] with v hv
  exact (F.score hv.2.1 hv.2.2 {hf with support := t v hv} ..).symm

lemma lift {p' q' c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c)
    (a b : ℝ) (hp' : p' * scale (shift D a) = c * p) (hq' : q' * scale (shift D b) = c * q)
    {f} (hf : TestOn (allowed p q) f) (x y) :
    F.kernel.score p' q' (liftTest (shift D a) (shift D b) f) x y =
      c * F.kernel.score p q f x y := by
  have sp : 0 < p' := pos_of_mul_pos_left (hp'.symm ▸ mul_pos hc hp) (scale_pos _).le
  have sq : 0 < q' := pos_of_mul_pos_left (hq'.symm ▸ mul_pos hc hq) (scale_pos _).le
  have log : Real.log q - Real.log p + (a-b) = Real.log q' - Real.log p' := by
    have l := congrArg Real.log hp'
    have r := congrArg Real.log hq'
    rw [Real.log_mul sp.ne' (scale_pos _).ne',Real.log_mul hc.ne' hp.ne',scale,time_shift,Real.log_exp] at l
    rw [Real.log_mul sq.ne' (scale_pos _).ne',Real.log_mul hc.ne' hq.ne',scale,time_shift,Real.log_exp] at r
    linarith only [l,r]
  rw [F.score sp sq (hf.liftTest _ _ hc.ne' hp' hq'), F.score hp hq hf]
  conv => rhs; rw [← integral_mul_left_eq_self (fun u => F.density p q x y u * f u)
    (shift D (a-b)), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have addr : shift D a * u * (shift D b)⁻¹ = shift D (a-b) * u := by
    rw [← shift_neg, mul_assoc,shift_comm _ u,← mul_assoc,← shift_add,sub_eq_add_neg]
  simp only [density,offset, ← mul_assoc, ← shift_add, log,liftTest,addr]
  rw [mul_right_comm p' _ (scale _),hp']

lemma scale_score (hp : 0 < p) (hq : 0 < q) {c : ℝ} (hc : 0 < c)
    {f} (hf : TestOn (allowed p q) f) (x y) :
    F.kernel.score (c*p) (c*q) f x y = c * F.kernel.score p q f x y := by
  simpa [liftTest_one] using F.lift (p':=c*p) (q':=c*q) hp hq hc 0 0 (by simp) (by simp) hf x y

lemma eq_iff (hp : 0 < p) (hq : 0 < q) (x y z w) :
    F.kernel.S p q x y = F.kernel.S p q z w ↔ F.cost x y = F.cost z w := by
  constructor
  · intro e
    have o := isOpen_allowed (D:=D) p q
    have c (x y) : ContinuousOn (fun u => ENNReal.ofReal (F.density p q x y u)) (allowed p q) :=
      ENNReal.continuous_ofReal.comp_continuousOn (F.continuousOn_density hp hq x y)
    have l := Measure.eqOn_of_ae_eq
      ((withDensity_eq_iff_of_sigmaFinite ((c x y).aemeasurable o.measurableSet)
        ((c z w).aemeasurable o.measurableSet)).mp e) (c x y) (c z w)
          (by rw [o.interior_eq]; exact subset_closure)
    have c' (x y) : Continuous (F.cost x y) :=
      F.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    funext t
    refine closure_minimal (s:=off) ?_ (isClosed_eq (c' x y) (c' z w)) (dense_off t)
    intro v hv
    let u := (shift D (Real.log q - Real.log p))⁻¹ * v
    have eu : offset p q u = v := mul_inv_cancel_left ..
    have m := (offset_allowed hp hq u).mp (by rwa [eu])
    have r := (ENNReal.ofReal_eq_ofReal_iff (F.nonneg_density hp q x y u)
      (F.nonneg_density hp q z w u)).mp (l m)
    unfold density tap at r
    rw [eu] at r
    exact (pow_left_inj₀ (F.nonneg ..) (F.nonneg ..) F.pos.ne').mp
      (inv_injective (mul_left_cancel₀ hp.ne' r))
  · intro e; simp [kernel,density,tap,e]

lemma alias_iff (x y) : F.kernel.Alias x y ↔ F.cost x y 1 = 0 := by
  constructor
  · intro h
    rw [(F.eq_iff zero_lt_one zero_lt_one x y y y).mp (h _ _ zero_lt_one zero_lt_one y)]
    exact F.zero y
  · intro h p q hp hq z
    apply (F.eq_iff hp hq ..).mpr
    funext t
    have h' : F.cost y x 1 = 0 := by simpa [h] using F.reversal y x 1
    exact le_antisymm (by simpa [h] using F.triangle x y z 1 t)
      (by simpa [h'] using F.triangle y x z 1 t)

lemma recovery {P : Set ℝ} (s : P ⊆ Ioi 0) (n : P.Nonempty) :
    F.kernel.Recovery P := by
  intro I z x y zp cov e
  obtain ⟨p,hp⟩ := n
  obtain ⟨a,h⟩ := F.recover x y (fun g s => by
    obtain ⟨i,ne,-,r⟩ := cov p hp g s
    exact ⟨i,ne,r⟩) (fun i j ne =>
      (F.eq_iff (s (zp i)) (s (zp j)) ..).mp (e i j ne).symm)
  exact ⟨a,fun i => (F.alias_iff ..).mpr (h i)⟩

end RealField

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
