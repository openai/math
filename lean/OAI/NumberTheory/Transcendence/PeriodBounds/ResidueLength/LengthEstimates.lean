module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResidueLength
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.PatternOps
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.EntropyLaws

/-!
# Measuring residue lengths: estimates

See also PeriodBounds.Entropy.Reading potentials and PeriodBounds.LimitStates.Grade for subobject
universal properties (also in PeriodRelations).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitLength
open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter DigitWindows
open scoped Topology

variable [Arena.Facts]

section
variable [Digit] {X Y Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
  {A B : Arena}

lemma bounds (e : X ≃ Q × K) (x : A X) {t : ℝ} (ht : 0 < t) :
    let err := (probe e x t ^ 2 - t ^ 2 * width Q) / (2*t) + A.length (gradeQ e x)
    0 ≤ err ∧ err ≤ dist x (A.anchor X 0) ^ 2 / (2*t) := by
  dsimp only
  have lo := (A.readRay Prod.fst).dist_sq_lower (run e x) t.toNNReal
  have hi := (A.readRay Prod.fst).dist_sq_upper (run e x) t.toNNReal
  rw [readRay_speed, shannon_fst, mul_pow, Real.sq_sqrt (width_nonneg _),
    ← entropy_eq_bus, entropy_run, ray_fst] at lo hi
  rw [ray_fst, NNReal.coe_zero, ← A.anchor_prod, ← A.run_anchor e, dist_run] at hi
  rw [probe, ← dist_run e, show e.symm = (invG e : _ ⇝ X) from rfl, run_inv',
    gradeQ_length]
  rw [Real.coe_toNNReal _ ht.le] at lo hi
  constructor <;> field_simp <;> linarith

variable [AddCommGroup X] {T : ℝ}

lemma cold {x : A X} (hx : Caps 0 T x) :
    dist x (A.anchor X 0) ^ 2 ≤ T ^ 2 * width X := by
  refine hx.dist_lower.trans ?_
  simp only [sub_zero, zero_mul, pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Upper.length_le hx.upper) hx.ordered

variable [AddCommGroup Y]

omit [Arena.Facts] in
lemma finer (p : Pattern X Y) : Nonempty (Fine p) := by
  obtain ⟨e,g,h⟩ := exists_inChart (p.good_left.incl.comp p.good_right.incl)
    (p.good_left.injective.comp p.good_right.injective)
  exact ⟨⟨_, e, g, h⟩⟩

omit [Alphabet X] in
lemma error [Alphabet Y] (p : Pattern X Y) (f : Fine p)
    {x : A X} (hx : Caps 0 T x) :
    |A.length (p.eval x) - (A.length (gradeQ f.e x) - A.length (gradeQ p.left x))| ≤ 2 * D x x := by
  let u := gradeK p.left x
  let v := gradeK p.right u
  let w := gradeK f.e x
  have hux : defect p.good_left.incl u x ≤ D x x := defect_gradeK_out p.good_left hx
  have huu : D u u ≤ D x x := (defect_gradeK_in p.good_left u x id).trans hux
  have hvu : defect p.good_right.incl v u ≤ D x x :=
    (defect_gradeK_out p.good_right (hx.gradeK p.good_left)).trans huu
  have hvx := (defect_comp p.good_right.incl p.good_left.incl v u x).trans
    (add_le_add hvu hux)
  have hx' : defect f.chart.incl w x ≤ D x x := defect_gradeK_out f.chart hx
  have hv : D w v ≤ D x x + D x x :=
    (defect_gradeK_in f.chart v x id).trans (by
      change defect f.chart.incl v x ≤ _
      rw [f.over]
      exact hvx)
  have hw : D v w ≤ D x x :=
    (defect_gradeK_in p.good_right w u id).trans
      ((defect_gradeK_in p.good_left w x p.good_right.incl).trans (by
        rw [f.over] at hx'
        exact hx'))
  have dn (a b : A p.R) : 0 ≤ D a b := defect_nonneg ..
  dsimp only [Pattern.eval]
  apply abs_le.mpr
  constructor <;> linarith [dn v w, dn w v, D_sub w v,
    grade_length p.left x, grade_length p.right u, grade_length f.e x]

variable {t L C ε δ : ℝ}

lemma radius (e : X ≃ Q × K) {x : A X} (hx : Caps 0 T x)
    (hw : width X ≤ C * L) (ht : 0 < t) :
    probe e x t ≤ (t+T)*√(C*L) := by
  have hw' : width Q ≤ C * L :=
    (le_add_of_nonneg_right (width_nonneg K)).trans
      (((width_prod _ _).symm.trans (width_congr e).symm).le.trans hw)
  have dc : dist x (A.anchor X 0) ≤ T * √(C*L) :=
    le_of_sq_le_sq (by
      rw [mul_pow, Real.sq_sqrt ((width_nonneg _).trans hw)]
      exact (cold hx).trans (mul_le_mul_of_nonneg_left hw (sq_nonneg _)))
      (mul_nonneg hx.ordered (Real.sqrt_nonneg _))
  unfold probe
  refine (dist_triangle x (A.anchor X 0) _).trans ?_
  rw [← A.run_anchor e.symm, dist_run, A.anchor_prod,
    dist_pack_right, A.dist_anchor, Real.dist_eq, zero_sub, abs_neg, abs_of_pos ht,
    ← A.anchor_prod, A.run_anchor, add_comm t, add_mul]
  exact add_le_add dc (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw') ht.le)

lemma compare_probe_core (ht : 0 < t) (hd : 0 ≤ δ)
    (e : X ≃ Q × K) (hl : 0 < L) (hw : width X ≤ C*L)
    {x : A X} {x' : B X} (hx : Caps 0 T x) (hx' : Caps 0 T x')
    (ha : |probe e x t - probe e x' t| ≤ δ*√L) :
    A.length (gradeQ e x) - B.length (gradeQ e x') ≤
      (δ * ((t+T)*√C/t) + T^2*C/(2*t))*L := by
  have htwo : 0 < 2*t := by positivity
  have hsq :
      (probe e x' t ^ 2 - probe e x t ^ 2)/(2*t) ≤ δ * ((t+T)*√C/t) * L := by
    rw [sq_sub_sq]
    have dr := add_le_add (radius e hx' hw ht) (radius e hx hw ht)
    have dl : probe e x' t - probe e x t ≤ δ * √L := by linarith [neg_le_abs (probe e x t - probe e x' t)]
    have hnn : 0 ≤ probe e x' t + probe e x t := add_nonneg dist_nonneg dist_nonneg
    refine (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left dl hnn).trans
      (mul_le_mul_of_nonneg_right dr (by positivity))) htwo.le).trans_eq ?_
    rw [Real.sqrt_mul' C hl.le]
    linear_combination (δ * ((t+T)*√C/t)) * Real.sq_sqrt hl.le
  have hc := div_le_div_of_nonneg_right
    ((cold hx).trans (mul_le_mul_of_nonneg_left hw (sq_nonneg _))) htwo.le
  linear_combination (bounds e x ht).2 + (bounds e x' ht).1 + hsq + hc

lemma compare [Alphabet Y] (ht : 0 < t) (hd : 0 ≤ δ)
    (budget : 4*δ + 2*(δ * ((t+T)*√C/t) + T^2*C/(2*t)) ≤ ε)
    (p : Pattern X Y) (f : Fine p)
    (hl : 0 < L) (hw : width X ≤ C*L)
    {x : A X} {x' : B X} (hx : Caps 0 T x) (hx' : Caps 0 T x')
    (dx : D x x ≤ δ * L) (dx' : D x' x' ≤ δ * L)
    (ha : |probe f.e x t - probe f.e x' t| ≤ δ*√L)
    (hb : |probe p.left x t - probe p.left x' t| ≤ δ*√L) :
    A.length (p.eval x) - B.length (p.eval x') ≤ ε * L := by
  rw [abs_sub_comm] at hb
  linear_combination compare_probe_core ht hd f.e hl hw hx hx' ha +
    compare_probe_core ht hd p.left hl hw hx' hx hb +
    (abs_le.mp (error p f hx)).2 + (abs_le.mp (error p f hx')).1 +
    2 * dx + 2 * dx' + mul_le_mul_of_nonneg_right budget hl.le

end

omit [Arena.Facts] in
lemma fund {ε : ℝ} (he : 0 < ε) (T C : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧
      4*δ + 2*(δ * ((t+T)*√C/t) + T^2*C/(2*t)) ≤ ε := by
  have h := tendsto_const_nhds.div_atTop (a := T^2*C)
    (show Tendsto (fun t : ℕ => (2:ℝ)*t) atTop atTop from
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  filter_upwards [h.eventually (gt_mem_nhds (half_pos he))] with t ht
  let f (δ : ℝ) := 4*δ + 2*(δ * ((t+T)*√C/t) + T^2*C/(2*t))
  have hf : Continuous f := by unfold f; fun_prop
  have low : f 0 < ε := by
    change T^2*C/(2*(t:ℝ)) < ε/2 at ht
    simp only [f, mul_zero, zero_add, zero_mul]
    linarith
  have ha : ∀ᶠ δ in 𝓝[>] (0:ℝ), f δ < ε :=
    hf.continuousAt.continuousWithinAt.eventually (gt_mem_nhds low)
  obtain ⟨δ,hg,hd⟩ := (ha.and self_mem_nhdsWithin).exists
  exact ⟨δ,hd,hg.le⟩

public theorem Claims.of_prerequisites : Claims where
  ray := by
    intro _ X Q K _ _ _ e A x t
    dsimp only
    refine ⟨?_, by simp, ?_, ?_⟩
    · rw [← ray_fst, readRay_apply, readRay_apply, A.run_read e.symm _ t.coe_nonneg]
      rfl
    · rw [readRay_speed, ← shannon_fst Q K, ← shannon_equiv e]
    · rw [gradeQ_length, neg_neg, entropy_eq_bus]
  bounds e _ x _ ht := LimitLength.bounds e x ht
  cold hx := LimitLength.cold hx
  finer := LimitLength.finer
  error p f _ _ _ hx := LimitLength.error p f hx
  modulus T C ε he := by
    filter_upwards [fund he T C, eventually_gt_atTop 0] with t h tpos
    obtain ⟨δ,hδ,g⟩ := h
    refine ⟨δ,hδ,?_⟩
    intro _ X Y _ _ _ _ p f L hl hw A B x x' hx hx' dx dx' ha hb
    have ht : (0:ℝ) < t := by positivity
    apply abs_sub_le_iff.mpr
    constructor
    · exact compare ht hδ.le g p f hl hw hx hx' dx dx' ha hb
    · rw [abs_sub_comm] at ha hb
      exact compare ht hδ.le g p f hl hw hx' hx dx' dx ha hb

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitLength
