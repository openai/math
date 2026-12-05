module

public import OAI.Yamabe.Surgery.ToricCorner.CenterHessian
public import OAI.Yamabe.Surgery.ToricCorner.ShearStatic
public import OAI.Yamabe.Surgery.ToricCorner.LabelLemmas

namespace OAI

/-!
# Potentials at a resolved corner

In sector momentum coordinates `(x,y)`, the ray potential `rim` intended for
large `y` is the sum of

* a pin potential in `x`, at a bend-dependent width `width`;
* a log potential in a displaced transverse coordinate `rise` (to allow
  gauge choice in accommodating a shear);
* a linear functional.

The pin already has a linear minus log tail. Thus the bend-dependent width
and linear functional can be chosen so that:

* for large `x` the total linear part becomes symmetric in `x,y`;
* the whole potential is preserved crossing the seam near `x=0`.

This achieves exactly matching strictly convex potentials on the whole
exterior of a (bounded) junction. Extend across the junction by regularized
max with a strict core in the developed plane, exploiting a gap between
asymptotic slopes. Matching of potentials (not just of Hessians) is important
for both the max construction and the scalar companion.

Here we package this extension step in a lemma; the requisite positivity of
the exterior Hessian is shown separately.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Matrix
open Filter Topology

namespace Yamabe.Surgery.ToricCorner.Center

def width (r : Seam) : ℝ := r.bend.scale

/-- Height beyond which the rim is visible. -/
def outerCutoff : ℝ := 10 * ExceptionalProfile.cut

def shift (r : Seam) (x : ℝ) : ℝ := r.amt * shearShift (width r) x

def rise (r : Seam) (p : Vec) : ℝ := p 1 + shift r (p 0)

def rim (r : Seam) (p : Vec) : ℝ :=
  ExceptionalProfile.F (width r) (p 0) - 1 - Real.log (rise r p) +
    ExceptionalProfile.a * (p 1 + r.bend.d / 2 * p 0)

def reduced (r : Seam) (x : ℝ) : ℝ :=
  ExceptionalProfile.F (width r) x - ExceptionalProfile.a * x / width r

/-- Smooth everywhere; rim behavior on both ends. -/
def outer (s : Sector) (p : Vec) : ℝ :=
  ExceptionalProfile.a * (p 0 + p 1) + reduced s.x.seam (p 0 + shift s.y.seam (p 1)) +
    reduced s.y.seam (p 1 + shift s.x.seam (p 0))

/-- Strict, with small asymptotic slope. -/
def innerPotential (M : ℝ) (s : Sector) (p : Vec) : ℝ :=
  let z := s.basis *ᵥ p
  M + 1/24 * (ExceptionalProfile.f (z 0) + ExceptionalProfile.f (z 1))

def potential (M : ℝ) (s : Sector) (p : Vec) : ℝ :=
  smoothMax (innerPotential M s p) (outer s p)

lemma width_bounds (r : Seam) : 1/2 ≤ width r ∧ width r ≤ 2 := r.bend.scale_bounds

lemma width_pos (r : Seam) : 0 < width r := lt_of_lt_of_le (by norm_num) (width_bounds r).1

lemma outerCutoff_large : 1 ≤ outerCutoff := by unfold outerCutoff; linarith [ExceptionalProfile.cut_one]

lemma F_smooth (s : ℝ) : ContDiff ℝ ∞ (ExceptionalProfile.F s) :=
  (ExceptionalProfile.f_contDiff.comp (contDiff_id.div_const s)).sub contDiff_const

lemma shift_smooth (r : Seam) : ContDiff ℝ ∞ (shift r) :=
  contDiff_const.mul (contDiff_const.mul
    (wave_contDiff.comp (contDiff_id.div_const (width r))))

lemma reduced_smooth (r : Seam) : ContDiff ℝ ∞ (reduced r) :=
  (F_smooth _).sub ((contDiff_const.mul contDiff_id).div_const _)

lemma outer_smooth (s : Sector) : ContDiff ℝ ∞ (outer s) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun p : Vec => p i) := contDiff_apply _ _ _
  exact ((contDiff_const.mul ((h 0).add (h 1))).add
    ((reduced_smooth _).comp ((h 0).add ((shift_smooth _).comp (h 1))))).add
      ((reduced_smooth _).comp ((h 1).add ((shift_smooth _).comp (h 0))))

lemma innerPotential_smooth (M : ℝ) (s : Sector) : ContDiff ℝ ∞ (innerPotential M s) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun p => ExceptionalProfile.f ((s.basis *ᵥ p) i)) :=
    ExceptionalProfile.f_contDiff.comp ((contDiff_apply _ _ _).comp (matrixMap s.basis).contDiff)
  exact contDiff_const.add (contDiff_const.mul ((h 0).add (h 1)))

lemma potential_smooth (M : ℝ) (s : Sector) : ContDiff ℝ ∞ (potential M s) :=
  smoothMax_smooth (innerPotential_smooth _ _) (outer_smooth _)

lemma potential_swap (M : ℝ) (s : Sector) :
    potential M s = fun p => potential M s.swap (switch *ᵥ p) := by
  funext p
  unfold potential
  congr 1
  · have e : switch *ᵥ (switch *ᵥ p) = p := by
      funext i
      fin_cases i <;> simp
    unfold innerPotential
    rw [s.swap_basis, ← Matrix.mulVec_mulVec, e]
  · simp only [outer, Sector.swap, switch_mulVec_zero, switch_mulVec_one]
    ring

private lemma cutoff (r : Seam) {y : ℝ} (hy : 6 * ExceptionalProfile.cut ≤ |y|) :
    shift r y = 0 := by
  have h : 3 * ExceptionalProfile.cut ≤ |y / width r| := by
    rw [abs_div, abs_of_pos (width_pos r), le_div_iff₀ (width_pos r)]
    calc
      _ ≤ 3 * ExceptionalProfile.cut * 2 :=
        mul_le_mul_of_nonneg_left (width_bounds r).2 (by linarith [ExceptionalProfile.cut_one])
      _ ≤ _ := by linarith
  rw [shift, shearShift, (wave_eventuallyEq_zero h).eq_of_nhds]
  simp

private lemma shift_bound (r : Seam) (y : ℝ) : |shift r y| ≤ 6 * ExceptionalProfile.cut := by
  rcases le_total (6 * ExceptionalProfile.cut) |y| with h|h
  · rw [cutoff r h, abs_zero]; linarith [ExceptionalProfile.cut_one]
  have ha := r.abs_amt_le
  rw [shift, shearShift, wave, ← mul_assoc (width r), mul_div_cancel₀ _ (width_pos r).ne',
    abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left
    (mul_nonneg (abs_nonneg y) (Real.smoothTransition.nonneg _)) ha).trans
      ((mul_le_of_le_one_right (abs_nonneg y) (Real.smoothTransition.le_one _)).trans h)

private lemma rise_large {p : Vec} (hy : outerCutoff < p 1) (r : Seam) :
    2 < rise r p := by
  unfold rise
  unfold outerCutoff at hy
  linarith [(abs_le.mp (shift_bound r (p 0))).1, ExceptionalProfile.cut_one]

lemma rise_pos {p : Vec} (hy : outerCutoff < p 1) (r : Seam) : 0 < rise r p :=
  lt_trans (by norm_num) (rise_large hy r)

lemma outer_rim (s : Sector) {p : Vec} (hy : outerCutoff < p 1) :
    outer s =ᶠ[𝓝 p] rim s.x.seam := by
  filter_upwards [(continuous_apply 1).continuousAt.eventually (lt_mem_nhds hy)]
    with q hq
  have hr := rise_pos hq s.x.seam
  have hr' : width s.y.seam ≤ |rise s.x.seam q| :=
    (width_bounds _).2.trans ((rise_large hq s.x.seam).le.trans (le_abs_self _))
  have hc : 6 * ExceptionalProfile.cut ≤ |q 1| :=
    le_trans (le_trans (show 6 * ExceptionalProfile.cut ≤ outerCutoff by
      unfold outerCutoff; linarith [ExceptionalProfile.cut_one]) (le_of_lt hq)) (le_abs_self _)
  rw [outer, cutoff _ hc, add_zero, reduced, reduced, ← rise,
    ExceptionalProfile.F_tail (width_pos _) hr', abs_of_pos hr, rim]
  have h : ExceptionalProfile.a * q 0 / width s.x.seam =
      ExceptionalProfile.a * q 0 * (1 - s.x.seam.bend.d/2) := by simp [width, Bend.scale]
  rw [h]
  ring

private lemma rise_near (r : Seam) {p : Vec} (hx : p 0 = 0) :
    rise r =ᶠ[𝓝 p] fun q => q 1 + r.amt * q 0 := by
  have hv : |p 0 / width r| ≤ 2 * ExceptionalProfile.cut := by
    rw [hx, zero_div, abs_zero]; linarith [ExceptionalProfile.cut_one]
  have ht : Tendsto (fun q : Vec => q 0 / width r) (𝓝 p) _ :=
    ((continuous_apply 0).div_const _).continuousAt
  filter_upwards [ht.eventually (wave_eventuallyEq hv)] with q hq
  rw [rise, shift, shearShift, hq, mul_div_cancel₀ _ (width_pos r).ne']

private lemma cross_map (b : Bend) {p : Vec} (hx : p 0 = 0) :
    Tendsto (fun q => b.cross *ᵥ q) (𝓝 p) (𝓝 p) := by
  have h : matrixMap b.cross p = p := b.cross_mulVec_fixed hx
  conv_rhs => rw [← h]
  exact (matrixMap b.cross).continuous.continuousAt

private lemma rim_cross (r : Seam) {p : Vec} (hx : p 0 = 0) :
    rim r =ᶠ[𝓝 p] fun q => rim r.rev (r.bend.cross *ᵥ q) := by
  have ha : r.rev.amt = r.bend.d - r.amt := by
    linarith [r.amt_add_rev]
  filter_upwards [rise_near r hx,
    (cross_map r.bend hx).eventually (rise_near r.rev hx)] with q h h'
  have he : rise r q = rise r.rev (r.bend.cross *ᵥ q) := by
    rw [h, h', Bend.cross_mulVec_zero, Bend.cross_mulVec_one, ha]
    ring
  rw [rim, rim, Bend.cross_mulVec_zero, Bend.cross_mulVec_one, ExceptionalProfile.F_neg, he,
    show width r.rev = width r from rfl, show r.rev.bend = r.bend from rfl]
  ring

private lemma outer_cross {s t : Sector} (hm : s.Match t) {p : Vec}
    (hx : p 0 = 0) (hy : outerCutoff < p 1) :
    outer s =ᶠ[𝓝 p] fun q => outer t (s.x.seam.bend.cross *ᵥ q) := by
  apply (outer_rim s hy).trans
  apply (rim_cross s.x.seam hx).trans
  have h := outer_rim t hy
  rw [hm.ray] at h
  exact (cross_map _ hx).eventually h.symm

private lemma pinchedProfile_quad (z w : Vec) (hw : w ≠ 0) :
    0 < ExceptionalProfile.j (z 0) * w 0 * w 0 + ExceptionalProfile.j (z 1) * w 1 * w 1 := by
  rw [mul_assoc, mul_assoc (ExceptionalProfile.j (z 1))]
  by_cases h : w 0 = 0
  · have h' : w 1 ≠ 0 := by
      intro hn; apply hw; funext i; fin_cases i <;> assumption
    rw [h, mul_zero, mul_zero, zero_add]
    exact mul_pos (ExceptionalProfile.j_pos _) (mul_self_pos.mpr h')
  · exact add_pos_of_pos_of_nonneg (mul_pos (ExceptionalProfile.j_pos _) (mul_self_pos.mpr h))
      (mul_nonneg (ExceptionalProfile.j_pos _).le (mul_self_nonneg _))

lemma innerPotential_curved (M : ℝ) {s : Sector} (hs : s.Valid) (p : Vec) :
    Curved (innerPotential M s) p := by
  let pro (i : Fin 2) : Vec →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (matrixMap s.basis)
  have h (i : Fin 2) :=
    (Jet.linear (p := p) (pro i)).then_scalar ExceptionalProfile.f_contDiff.contDiffAt
  have hf : deriv ExceptionalProfile.f = ExceptionalProfile.f' := funext fun x => (ExceptionalProfile.f_hasDerivAt x).deriv
  have hj : deriv ExceptionalProfile.f' = ExceptionalProfile.j := funext fun x => (ExceptionalProfile.f'_hasDerivAt x).deriv
  intro v hv
  change 0 < fderiv ℝ (fderiv ℝ (fun q =>
    M + 1/24 * (ExceptionalProfile.f (pro 0 q) + ExceptionalProfile.f (pro 1 q)))) p v v
  rw [((Jet.const M).add (((h 0).add (h 1)).cmul (1/24))).snd, hf, hj]
  simp only [mul_zero, zero_add]
  have hi : Function.Injective s.basis.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, ← abs_pos, hs.det_basis]
    exact zero_lt_one
  have hw : s.basis *ᵥ v ≠ 0 := by simpa using hi.ne hv
  exact mul_pos (by norm_num) (pinchedProfile_quad (s.basis *ᵥ p) _ hw)

private lemma reduced_lower (r : Seam) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : ℝ, -ε * |x| - C ≤ reduced r x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-(width r)) (width r)) (reduced_smooth r).continuous.continuousOn
  refine ⟨max C (-Real.log ε), fun x => ?_⟩
  rcases le_total |x| (width r) with h|h
  · have hb := hC x (abs_le.mp h)
    rw [Real.norm_eq_abs, abs_le] at hb
    linarith [mul_nonneg hε.le (abs_nonneg x), le_max_left C (-Real.log ε)]
  · have hx := (width_pos r).trans_le h
    have hl := Real.log_le_sub_one_of_pos (mul_pos hε hx)
    rw [Real.log_mul hε.ne' hx.ne', Real.log_abs] at hl
    rw [reduced, ExceptionalProfile.F_tail (width_pos _) h]
    have hh : ExceptionalProfile.a * x / width r ≤ ExceptionalProfile.a * |x| / width r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_abs_self x) ExceptionalProfile.a_pos.le) (width_pos _).le
    linarith [le_max_right C (-Real.log ε)]

private lemma shifted_lower (r t : Seam) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x y : ℝ, 0 ≤ x → -ε * x - C ≤ reduced r (x + shift t y) := by
  obtain ⟨C, hC⟩ := reduced_lower r ε hε
  refine ⟨C + ε * (6 * ExceptionalProfile.cut), fun x y hx => le_trans ?_ (hC _)⟩
  have h : |x + shift t y| ≤ x + 6 * ExceptionalProfile.cut :=
    (abs_add_le _ _).trans (add_le_add (abs_of_nonneg hx).le (shift_bound t y))
  linarith [mul_le_mul_of_nonneg_left h hε.le]

private lemma outer_grows (s : Sector) :
    ∃ C : ℝ, ∀ p : Vec, 0 ≤ p 0 → 0 ≤ p 1 →
      ExceptionalProfile.a / 2 * (p 0 + p 1) - C ≤ outer s p := by
  have ha := half_pos ExceptionalProfile.a_pos
  obtain ⟨C, hC⟩ := shifted_lower s.x.seam s.y.seam _ ha
  obtain ⟨D, hD⟩ := shifted_lower s.y.seam s.x.seam _ ha
  refine ⟨C+D, fun p hx hy => ?_⟩
  unfold outer
  linarith [hC _ (p 1) hx, hD _ (p 0) hy]

private lemma f_upper : ∃ C : ℝ, ∀ x :
    ℝ, ExceptionalProfile.f x ≤ ExceptionalProfile.a * |x| + C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (K := Set.Icc (-1) 1) ExceptionalProfile.f_contDiff.continuous.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  rcases le_total |x| 1 with h|h
  · exact (hC ⟨x, abs_le.mp h, rfl⟩).trans ((le_max_left _ _).trans
      (le_add_of_nonneg_left (mul_nonneg ExceptionalProfile.a_pos.le (abs_nonneg _))))
  · rw [ExceptionalProfile.f_tail h, ← Real.log_abs]
    linarith [Real.log_nonneg h, le_max_right C 0]

private lemma innerPotential_grows (M : ℝ) {s : Sector} (hs : s.Valid) :
    ∃ C : ℝ, ∀ p : Vec, 0 ≤ p 0 → 0 ≤ p 1 →
      innerPotential M s p ≤ ExceptionalProfile.a / 4 * (p 0 + p 1) + C := by
  obtain ⟨D, hD⟩ := f_upper
  refine ⟨M + D/12, fun p hx hy => ?_⟩
  have h (i : Fin 2) :
      ExceptionalProfile.f ((s.basis *ᵥ p) i) ≤ ExceptionalProfile.a * (3 * (p 0 + p 1)) + D := by
    apply (hD _).trans
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ ExceptionalProfile.a_pos.le
    simp only [Matrix.mulVec, dotProduct, Sector.basis, Matrix.of_apply, Fin.sum_univ_two]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy, mul_add]
    gcongr <;> exact_mod_cast hs.small i _
  unfold innerPotential
  dsimp
  linarith [h 0, h 1]

private lemma gap (M : ℝ) {s : Sector} (hs : s.Valid) :
    ∀ᶠ B in atTop, ∀ p : Vec, 0 ≤ p 0 → B ≤ p 1 → innerPotential M s p + 1 < outer s p := by
  obtain ⟨C, hC⟩ := outer_grows s
  obtain ⟨D, hD⟩ := innerPotential_grows M hs
  filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop ((C+D+1)/(ExceptionalProfile.a/4))]
    with B hB h p hx hy
  have hy' := hB.trans hy
  have h' := h.trans_le (hy.trans (le_add_of_nonneg_left hx))
  rw [div_lt_iff₀ (by linarith [ExceptionalProfile.a_pos])] at h'
  linarith [hC p hx hy', hD p hx hy']

def square (R : ℝ) : Set Vec := Set.Icc 0 (fun _ => R)

lemma square_compact (R : ℝ) : IsCompact (square R) := isCompact_Icc

lemma square_mem {R : ℝ} {p : Vec} (hx : 0 ≤ p 0) (hy : 0 ≤ p 1)
    (hx' : p 0 ≤ R) (hy' : p 1 ≤ R) : p ∈ square R := by
  constructor <;> intro i <;> fin_cases i <;> assumption

lemma eventually_uniform {P : ℝ → Sector → Prop}
    (h : ∀ s : Sector, s.Valid → ∀ᶠ x in atTop, P x s) :
    ∀ᶠ x in atTop, ∀ s : Sector, s.Valid → P x s := by
  have h' : ∀ᶠ x in atTop, ∀ s : {s : Sector // s.Valid}, P x s :=
    eventually_all.mpr fun s => h s.1 s.2
  exact h'.mono fun _ hx s hs => hx ⟨s,hs⟩

/-- The core starts above the exterior layer on the junction. -/
def Starts (M R : ℝ) : Prop :=
  ∀ (s : Sector), s.Valid → ∀ p ∈ square R, outer s p < innerPotential M s p

lemma exists_start (R : ℝ) : ∃ M, Starts M R := by
  apply Eventually.exists (f := atTop)
  unfold Starts
  apply eventually_uniform
  intro s _
  obtain ⟨D, hD⟩ := (square_compact R).bddAbove_image
    ((outer_smooth s).continuous.sub (innerPotential_smooth 0 s).continuous).continuousOn
  filter_upwards [eventually_gt_atTop D] with M h p hp
  have hd : outer s p - innerPotential 0 s p < M := (hD ⟨p,hp,rfl⟩).trans_lt h
  rw [show innerPotential M s p = M + innerPotential 0 s p by simp [innerPotential]]
  exact sub_lt_iff_lt_add.mp hd

lemma potential_tail (M : ℝ) :
    ∀ᶠ B in atTop, ∀ (s : Sector), s.Valid → ∀ (p : Vec), 0 ≤ p 0 → B ≤ p 1 →
      potential M s =ᶠ[𝓝 p] outer s := by
  apply eventually_uniform
  intro s hs
  filter_upwards [gap M hs] with B h p hx hy
  exact (((innerPotential_smooth M s).continuous.continuousAt.add continuousAt_const).eventually_lt
    (outer_smooth s).continuous.continuousAt (h p hx hy)).mono fun _ hz => smoothMax_right hz.le

variable {M R : ℝ} {s t : Sector} {p : Vec}

private lemma potential_low (h : Starts M R) (hs : s.Valid) (hp : p ∈ square R) :
    potential M s =ᶠ[𝓝 p] fun q => innerPotential M s q + bend 0 :=
  ((outer_smooth s).continuous.continuousAt.eventually_lt
    (innerPotential_smooth M s).continuous.continuousAt (h s hs p hp)).mono fun _ hz => smoothMax_left hz.le

lemma potential_cross (hR : outerCutoff ≤ R) (h : Starts M R)
    (hs : s.Valid) (ht : t.Valid) (hm : s.Match t) (hx : p 0 = 0) (hy : 0 ≤ p 1) :
    potential M s =ᶠ[𝓝 p] fun q => potential M t (s.x.seam.bend.cross *ᵥ q) := by
  have he (q : Vec) : innerPotential M t (s.x.seam.bend.cross *ᵥ q) = innerPotential M s q := by
    unfold innerPotential
    rw [Matrix.mulVec_mulVec, hm.basis]
  rcases le_or_gt (p 1) R with hl|hl
  · have hp := square_mem hx.ge hy (hx.le.trans (hy.trans hl)) hl
    filter_upwards [potential_low h hs hp,
      (cross_map s.x.seam.bend hx).eventually (potential_low h ht hp)] with q hq hq'
    rw [hq, hq', he q]
  · filter_upwards [outer_cross hm hx (hR.trans_lt hl)] with q hq
    rw [potential, potential, hq, he q]

/-- By swap compatibility this half-domain positivity result suffices. -/
lemma potential_good (h : Starts M R)
    (hs : s.Valid) (hx : 0 ≤ p 0) (hy : p 0 ≤ p 1)
    (houter : R ≤ p 1 → (geometry (outer s) p).IsPositive) :
    (geometry (potential M s) p).IsPositive := by
  rw [geometry_good (potential_smooth M s)]
  apply curved_smoothMax (innerPotential_smooth M s) (outer_smooth s) (innerPotential_curved M hs p)
  intro hgt
  apply (geometry_good (outer_smooth s)).mp
  apply houter
  by_contra! hn
  exact (h s hs p (square_mem hx (hx.trans hy) (hy.trans hn.le) hn.le)).not_gt hgt

lemma potential_geometry_cross (hR : outerCutoff ≤ R) (h : Starts M R)
    (hs : s.Valid) (ht : t.Valid) (hm : s.Match t) (hx : p 0 = 0) (hy : 0 ≤ p 1) :
    geometry (potential M s) =ᶠ[𝓝 p]
      pullCoord s.x.seam.bend.cross (geometry (potential M t)) := by
  rw [← geometry_transition (potential_smooth M t)]
  · exact geometry_congr (potential_cross hR h hs ht hm hx hy)
  · simp

lemma potential_geometry_swap (M : ℝ) (s : Sector) :
    geometry (potential M s) = pullCoord switch (geometry (potential M s.swap)) := by
  rw [potential_swap M s, geometry_transition (potential_smooth M s.swap)]
  simp

end Yamabe.Surgery.ToricCorner.Center

end

end

end OAI
