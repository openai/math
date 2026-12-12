module

public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Kernel
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Properties of the Eisenstein differences

In weight two the series written as a difference is literal: summing
the two parts separately isn't justified. To reindex we first insert
a radial cutoff. The same cutoff will let us unfold the regulator.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

open Filter Topology
variable {m M : ℕ}

def scale (M : ℕ) (δ : ℝ) (z : ℂ) : ℝ := δ * M^2 / z.im

def piece (k : Part m) (δ : ℝ) (r : ZMod M) (z : ℂ) : Index → ℂ :=
  cutLat k (scale M δ z) r z

def term (k : Part m) (δ : ℝ) (r s : ZMod M) (z : ℂ) (p : Index) : ℂ :=
  piece k δ r z p - piece k δ s z p

def single (k : Part m) (δ : ℝ) (r : ZMod M) (z : ℂ) : ℂ :=
  ∑' p, piece k δ r z p

def series (k : Part m) (δ : ℝ) (r s : ZMod M) (z : ℂ) : ℂ :=
  ∑' p, term k δ r s z p

lemma piece_zero (k : Part m) (r : ZMod M) (z : ℂ) (p : Index) :
    piece k 0 r z p = raw k z (lat r z p) := by
  simp [piece,scale,cutLat,cut_zero]

lemma eis_eq (m : ℕ) (r s : ZMod M) (z : ℂ) :
    eis m r s z = series (m := m) .hol 0 r s z := by
  simp [eis,series,term,piece_zero,raw]

lemma P_eq (r s : ZMod M) (z : ℂ) (b : Bits m) :
    P m r s z b = series (.prim b) 0 r s z := by
  simp [P,series,term,piece_zero,raw]

variable [NeZero M] {r s : ZMod M} {z : ℂ} {δ : ℝ}

lemma scale_pos (M : ℕ) [NeZero M] (hδ : 0 < δ) (hz : 0 < z.im) :
    0 < scale M δ z := by
  unfold scale
  have : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  positivity

lemma piece_summable (k : Part m) (hδ : 0 < δ) (hr : r ≠ 0) (hz : 0 < z.im) :
    Summable (piece k δ r z) :=
  ((tail_sum r).mul_left _).of_norm_bounded
    (cutLat_bound k (scale_pos M hδ hz) hr hz)

def maj (r s : ZMod M) (p : Index) : ℝ :=
  tailW r p ^ 3 + tailW s p ^ 3

lemma maj_sum (r s : ZMod M) : Summable (maj r s) :=
  (tail_sum r).add (tail_sum s)

omit [NeZero M] in
lemma maj_nonneg (r s : ZMod M) (p : Index) : 0 ≤ maj r s p := by
  unfold maj
  have := tail_nonneg r p
  have := tail_nonneg s p
  positivity

lemma series_sub_single (k : Part m) (hδ : 0 < δ)
    (hr : r ≠ 0) (hs : s ≠ 0) (hz : 0 < z.im) :
    series k δ r s z = single k δ r z - single k δ s z :=
  (piece_summable k hδ hr hz).tsum_sub (piece_summable k hδ hs hz)

lemma bound_term (k : Part m) (hδ : 0 ≤ δ)
    (hr : r ≠ 0) (hs : s ≠ 0) (hz : 0 < z.im) (p : Index) :
    ‖term k δ r s z p‖ ≤ 4 * env M z ^ (2*m+4) * maj r s p :=
  cutLat_diff k (by unfold scale; positivity) hr hs hz p

lemma summable_term (k : Part m) (hδ : 0 ≤ δ)
    (hr : r ≠ 0) (hs : s ≠ 0) (hz : 0 < z.im) :
    Summable (term k δ r s z) :=
  ((maj_sum ..).mul_left _).of_norm_bounded (bound_term k hδ hr hs hz)

lemma bound_series (k : Part m) (hδ : 0 ≤ δ)
    (hr : r ≠ 0) (hs : s ≠ 0) (hz : 0 < z.im) :
    ‖series k δ r s z‖ ≤
      (4 * (M+3)^(2*m+4) * ∑' p, maj r s p) * size z ^ (2*(2*m+4)) := by
  have h := (summable_term k hδ hr hs hz).norm
  apply ((norm_tsum_le_tsum_norm h).trans
    (h.tsum_le_tsum (bound_term k hδ hr hs hz) ((maj_sum ..).mul_left _))).trans
  rw [tsum_mul_left]
  unfold env
  rw [mul_pow, ← pow_mul]
  exact le_of_eq (by ac_rfl)

lemma limit_series (k : Part m) (hr : r ≠ 0) (hs : s ≠ 0) (hz : 0 < z.im) :
    Tendsto (fun δ => series k δ r s z) (𝓝[>] 0) (𝓝 (series k 0 r s z)) := by
  refine tendsto_tsum_of_dominated_convergence ((maj_sum ..).mul_left _) ?_
    (eventually_nhdsWithin_of_forall (fun δ (hδ : 0 < δ) => bound_term k hδ.le hr hs hz))
  intro p
  refine (show Continuous (fun δ => term k δ r s z p) from ?_).continuousWithinAt
  unfold term piece cutLat
  have hc : Continuous (fun δ => scale M δ z) := by unfold scale; fun_prop
  exact ((continuous_cut ..).comp hc).sub ((continuous_cut ..).comp hc)

lemma contracted_eq (m : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) (hz : 0 < z.im) :
    contracted m r s z = series (m := m) .pair 0 r s z := by
  change ∑ b : Bits m, P m r s z b * ∏ i, pairing z (b i) = _
  simp_rw [mul_comm (P m _ _ _ _), P_eq, series, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum]
  · simp only [term, piece_zero, raw, mul_sub, Finset.sum_sub_distrib, contraction]
  · exact fun b _ => (summable_term (.prim b) le_rfl hr hs hz).mul_left _

private lemma open_up : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

lemma tlu (k : Part m) (hδ : 0 ≤ δ) (hr : r ≠ 0) (hs : s ≠ 0) :
    TendstoLocallyUniformlyOn (fun σ z => ∑ p ∈ σ, term k δ r s z p)
      (series k δ r s) atTop {z : ℂ | 0 < z.im} := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  let c x := 4 * env M x ^ (2*m+4)
  have hc : ContinuousAt c z := by
    unfold c env
    have := continuousAt_size hz
    fun_prop
  let T := {x | 0 < x.im ∧ c x < c z + 1}
  have ht : T ∈ 𝓝 z := inter_mem (open_up.mem_nhds hz) (hc.eventually
    (gt_mem_nhds (lt_add_one _)))
  refine ⟨T, mem_nhdsWithin_of_mem_nhds ht, ?_⟩
  refine tendstoUniformlyOn_tsum ((maj_sum r s).mul_left (c z + 1)) (fun p x hx => ?_)
  exact (bound_term k hδ hr hs hx.1 p).trans
    (mul_le_mul_of_nonneg_right hx.2.le (maj_nonneg ..))

lemma hol_diff (m : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) :
    DifferentiableOn ℂ (series (m := m) .hol 0 r s) {z : ℂ | 0 < z.im} := by
  refine (tlu .hol le_rfl hr hs).differentiableOn (Eventually.of_forall (fun σ z hz => ?_)) open_up
  have hf (p : Index) (t : ZMod M) (ht : t ≠ 0) :
      DifferentiableAt ℂ (fun x => 1 / lat t x p ^ (m+2)) z :=
    (differentiableAt_const _).div
      ((show DifferentiableAt ℂ (fun x => lat t x p) z from by unfold lat; fun_prop).pow _)
      (pow_ne_zero _ (lat_bound ht p hz).1)
  simp only [term,piece_zero,raw]
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  exact fun p _ => (hf p r hr).sub (hf p s hs)

lemma term_deriv (b : Bits m) (hr : r ≠ 0) (hs : s ≠ 0) (hz : 0 < z.im) (p : Index) :
    HasFDerivAt (fun x => term (.prim b) 0 r s x p)
      (imMul (term (m := m) .hol 0 r s z p * ∏ i, v z (b i))) z := by
  have h (t : ZMod M) (ht : t ≠ 0) :=
    hasFDerivAt_line p.1 (p.2 + t.val / (M:ℝ)) (j := fun x => lat t x p)
      (fun x => by simp only [lat,Complex.ofReal_add,Complex.ofReal_intCast,Complex.ofReal_div,
        Complex.ofReal_natCast,add_assoc]) z (lat_bound ht p hz).1 b
  simp only [term,piece_zero,raw,sub_mul,map_sub]
  exact (h r hr).sub (h s hs)

lemma diff_v_prod (b : Bits m) : Differentiable ℂ (fun x => ∏ i, v x (b i)) := by
  apply Differentiable.fun_finsetProd
  intro i _
  by_cases h : b i = 0 <;> simp [v,h]

lemma series_deriv (b : Bits m) (hr : r ≠ 0) (hs : s ≠ 0) (hz : 0 < z.im) :
    HasFDerivAt (series (.prim b) 0 r s)
      (imMul (series (m := m) .hol 0 r s z * ∏ i, v z (b i))) z := by
  let V x := ∏ i, v x (b i)
  have hV : TendstoLocallyUniformlyOn (fun _ : Finset Index => V) V atTop
      {z : ℂ | 0 < z.im} := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    exact fun _ h => Eventually.of_forall fun _ _ _ => refl_mem_uniformity h
  have hD := imMul.uniformContinuous.comp_tendstoLocallyUniformlyOn
    ((tlu .hol le_rfl hr hs).mul₀ hV (hol_diff m hr hs).continuousOn
      (diff_v_prod b).continuous.continuousOn)
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn
    (f := fun σ x => ∑ p ∈ σ, term (.prim b) 0 r s x p) open_up hD ?_
    (fun _ hx => (summable_term _ le_rfl hr hs hx).hasSum) hz
  intro σ x hx
  simp only [Function.comp_apply, Pi.mul_apply, Finset.sum_mul, map_sum]
  exact HasFDerivAt.fun_sum (fun p _ => term_deriv b hr hs hx p)

lemma prim_smooth (b : Bits m) (hr : r ≠ 0) (hs : s ≠ 0) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (series (.prim b) 0 r s) {z : ℂ | 0 < z.im} := by
  rw [show (↑(⊤ : ℕ∞) : WithTop ℕ∞) = ↑(⊤ : ℕ∞) + 1 by simp,
    contDiffOn_succ_iff_fderiv_of_isOpen open_up]
  refine ⟨fun _ hz => (series_deriv b hr hs hz).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have hd := (hol_diff m hr hs).mul (diff_v_prod b).differentiableOn
  exact (imMul.contDiff.comp_contDiffOn ((hd.contDiffOn open_up).restrict_scalars ℝ)).congr
    (fun _ hz => (series_deriv b hr hs hz).fderiv)

section Slash

open Matrix

variable (g : Gamma0 M)

omit [NeZero M] in
lemma shift_residue (r : ZMod M) (q : Row) (hq : residue r q) :
    residue (r * Gamma0Map M g) (q ᵥ* g.val) := by
  constructor
  · simp [vecMul, dotProduct, Fin.sum_univ_two, hq.1, Gamma0_mem.mp g.prop]
  · change _ = r * (g.val 1 1 : ZMod M)
    simp [vecMul, dotProduct, Fin.sum_univ_two,hq.1,hq.2]

omit [NeZero M] in
lemma shift_back (r : ZMod M) :
    r * Gamma0Map M g * Gamma0Map M g⁻¹ = r := by
  rw [mul_assoc, ← map_mul,mul_inv_cancel,map_one,mul_one]

omit [NeZero M] in
lemma shift_ne (hr : r ≠ 0) : r * Gamma0Map M g ≠ 0 :=
  fun h => hr (by rw [← shift_back g r,h,zero_mul])

lemma shift_index (r : ZMod M) :
    ∃ e : Equiv.Perm Index, ∀ p,
      row (r * Gamma0Map M g) (e p) = row r p ᵥ* g.val := by
  let r' := r * Gamma0Map M g
  choose f hf using fun p => (residue_iff r' _).mp (shift_residue g r _ (residue_row _ p))
  have back (p) : residue r (row r' p ᵥ* (g⁻¹).val) := by
    simpa only [r',shift_back] using shift_residue g⁻¹ r' _ (residue_row _ p)
  choose i hi using fun p => (residue_iff r _).mp (back p)
  refine ⟨⟨f,i,fun p => row_injective r ?_,fun p => row_injective r' ?_⟩,hf⟩
  · rw [hi,hf,vecMul_vecMul]
    change row r p ᵥ* (g * g⁻¹).val.val = _
    rw [mul_inv_cancel]
    exact vecMul_one _
  · rw [hf,hi,vecMul_vecMul]
    change row r' p ᵥ* (g⁻¹ * g).val.val = _
    rw [inv_mul_cancel]
    exact vecMul_one _

lemma lat_slash (γ : SL(2, ℤ)) (z : ℍ) {p p' : Index}
    (he : row s p' = row r p ᵥ* γ) :
    lat r ↑(γ • z) p * denom γ z = lat s z p' := by
  rw [lat_row, lat_row, he, div_mul_eq_mul_div, add_mul, mul_assoc, sl_mul_denom,
    ModularGroup.denom_apply]
  simp [vecMul,dotProduct,Fin.sum_univ_two]
  ring

omit [NeZero M] in
lemma radial_slash (γ : SL(2, ℤ)) (z : ℍ) {j j' : ℂ}
    (he : j * denom γ z = j') :
    radial (scale M δ ↑(γ • z)) ‖j‖ = radial (scale M δ z) ‖j'‖ := by
  rw [radial,radial,← he,norm_mul,scale,scale,coe_im,coe_im,
    ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,div_div_eq_mul_div]
  ring_nf

lemma slash_single_hol (m : ℕ) (δ : ℝ) (r : ZMod M) (z : ℍ) :
    single (m := m) .hol δ r ↑(g.val • z) =
      denom g.val z ^ (m+2) * single (m := m) .hol δ (r * Gamma0Map M g) z := by
  obtain ⟨e,he⟩ := shift_index g r
  unfold single
  rw [← e.tsum_eq (piece _ _ (r * _) _), ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have h := lat_slash _ z (he p)
  simp only [piece, cutLat, cut, raw, radial_slash _ _ h]
  rw [← h, mul_pow]
  have hn : denom g.val z ^ (m+2) ≠ 0 := pow_ne_zero _ (denom_ne_zero _ _)
  field_simp

def action (γ : SL(2, ℤ)) (b c : Bits m) : ℂ := ∏ i, γ (b i) (c i)

lemma slash_single_prim (b : Bits m) (hδ : 0 < δ) (hr : r ≠ 0) (z : ℍ) :
    single (.prim b) δ r ↑(g.val • z) =
      ∑ c, action g.val b c * single (.prim c) δ (r * Gamma0Map M g) z := by
  obtain ⟨e,he⟩ := shift_index g r
  simp_rw [single, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum]
  swap
  · exact fun _ _ => (piece_summable _ hδ (shift_ne g hr) z.2).mul_left _
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun p => ?_
  have h := lat_slash _ z (he p)
  simp only [piece,cutLat,cut,raw,radial_slash _ _ h]
  rw [slash_line _ _ h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma slash_eis (m : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) (z : ℍ) :
    eis m r s ↑(g.val • z) =
      denom g.val z ^ (m+2) * eis m (r * Gamma0Map M g) (s * Gamma0Map M g) z := by
  rw [eis_eq,eis_eq]
  apply tendsto_nhds_unique (limit_series .hol hr hs (g.val • z).2)
  refine ((limit_series (m := m) .hol (shift_ne g hr) (shift_ne g hs) z.2).const_mul
    (denom g.val z ^ (m+2))).congr' ?_
  apply eventually_nhdsWithin_of_forall
  intro δ hδ
  beta_reduce
  rw [series_sub_single _ hδ hr hs (g.val • z).2,
    series_sub_single _ hδ (shift_ne g hr) (shift_ne g hs) z.2,
    slash_single_hol, slash_single_hol, mul_sub]

lemma slash_P (b : Bits m) (hr : r ≠ 0) (hs : s ≠ 0) (z : ℍ) :
    P m r s ↑(g.val • z) b =
      ∑ c, action g.val b c * P m (r * Gamma0Map M g) (s * Gamma0Map M g) z c := by
  simp_rw [P_eq]
  apply tendsto_nhds_unique (limit_series (.prim b) hr hs (g.val • z).2)
  refine (tendsto_finsetSum _ fun c _ =>
    (limit_series (.prim c) (shift_ne g hr) (shift_ne g hs) z.2).const_mul
      (action g.val b c)).congr' ?_
  apply eventually_nhdsWithin_of_forall
  intro δ hδ
  simp only [series_sub_single _ hδ hr hs (g.val • z).2,
    series_sub_single _ hδ (shift_ne g hr) (shift_ne g hs) z.2,
    slash_single_prim g b hδ hr, slash_single_prim g b hδ hs, mul_sub,
    Finset.sum_sub_distrib]

def center (M : ℕ) : Gamma0 M := ⟨-1, by simp [Gamma0_mem]⟩

omit [NeZero M] in
lemma shift_center (r : ZMod M) : -r * Gamma0Map M (center M) = r := by
  simp [center,Gamma0Map]

lemma action_center (b c : Bits m) :
    action (-1) b c = if c = b then (-1)^m else (0:ℂ) := by
  split
  next h => subst c; simp [action]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi])

lemma neg_eis (m : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) (hz : 0 < z.im) :
    eis m (-r) (-s) z = (-1)^m * eis m r s z := by
  have h := slash_eis (center M) m (neg_ne_zero.mpr hr) (neg_ne_zero.mpr hs) ⟨z,hz⟩
  rw [shift_center,shift_center] at h
  rw [ModularGroup.denom_apply] at h
  simpa [center,pow_add] using h

lemma neg_P (b : Bits m) (hr : r ≠ 0) (hs : s ≠ 0) (hz : 0 < z.im) :
    P m (-r) (-s) z b = (-1)^m * P m r s z b := by
  have h := slash_P (center M) b (neg_ne_zero.mpr hr) (neg_ne_zero.mpr hs) ⟨z,hz⟩
  simp_rw [shift_center] at h
  simpa [center,action_center] using h

end Slash

lemma sub_series (k : Part m) {u : ZMod M}
    (hr : r ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (hz : 0 < z.im) :
    series k 0 r u z - series k 0 s u z = series k 0 r s z := by
  rw [series,series,← (summable_term k le_rfl hr hu hz).tsum_sub
    (summable_term k le_rfl hs hu hz)]
  simp [term,series]

lemma properties (m : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) : EisProps m r s where
  summable hz := by
    exact (summable_term (m := m) .hol le_rfl hr hs hz).congr fun p => by
      simp [term,piece_zero,raw]
  differentiableAt hz := by
    rw [show eis m r s = _ from funext (eis_eq m r s)]
    exact (hol_diff m hr hs _ hz).differentiableAt (open_up.mem_nhds hz)
  polyBound := ⟨_, _, fun _ hz => by rw [eis_eq]; exact bound_series _ le_rfl hr hs hz⟩
  polyBoundP := by
    refine ⟨4 * (M+3)^(2*m+4) * ∑' p, maj r s p, 2*(2*m+4), fun x hx => ?_⟩
    have hm : 0 ≤ ∑' p, maj r s p := tsum_nonneg (maj_nonneg _ _)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun b => ?_)
    rw [P_eq]
    exact bound_series _ le_rfl hr hs hx
  contDiffP hz := by
    refine contDiffAt_pi.mpr (fun b => ?_)
    simp_rw [P_eq]
    exact (prim_smooth b hr hs).contDiffAt (open_up.mem_nhds hz)
  fderivP {x} hz w b := by
    have hp : P m r s = fun y b => series (.prim b) 0 r s y :=
      funext fun _ => funext fun _ => P_eq ..
    rw [hp, (hasFDerivAt_pi.mpr (fun b => series_deriv b hr hs hz)).fderiv, eis_eq]
    exact imMul_apply ..
  conjP _ b := by
    simp only [P,Complex.conj_tsum, map_sub,conj_line]
    simp_rw [← tsum_neg]
    exact tsum_congr fun _ => by ring
  slash hg x := by
    rw [← ModularGroup.denom_apply]
    exact slash_eis ⟨_,hg⟩ m hr hs x
  slashP hg x b := slash_P ⟨_,hg⟩ b hr hs x
  neg hz := neg_eis _ hr hs hz
  negP hz b := neg_P b hr hs hz
  sub hu _ hz := by simp_rw [eis_eq]; exact sub_series _ hr hs hu hz
  subP hu _ hz := by
    ext b : 1
    simp_rw [Pi.sub_apply,P_eq]
    exact sub_series _ hr hs hu hz

theorem EisSpec.assemblyStep : EisSpec where
  props m _ _ _ _ hr hs := properties m hr hs
  summable_single {m} hm _ _ r hr x hx := by
    have h : Summable (piece (m := m) .hol 0 r x) :=
      ((tail_sum r).mul_left _).of_norm_bounded
        (cutLat_pos_degree .hol hm (by simp [scale]) hr hx)
    exact h.congr fun p => piece_zero (.hol) _ _ _

/-! ## Cutoff at a row placed at infinity -/

/-- Scalar prefactor at the seed row of gcd e. -/
def header (m M e : ℕ) : ℂ :=
  (2 * Complex.I)^(m+1) * ((M : ℂ) / e)^(m+2) / ((m:ℂ)+1)

/-- Radial factor after including the power of the width. -/
def ramp (m : ℕ) (t y : ℝ) : ℂ :=
  (max (y - t) 0 : ℝ)^(m+1)

lemma seed (m M e : ℕ) [NeZero M] (z : ℍ) (δ : ℝ) :
    cut (m := m) .pair (scale M δ z) z ((e : ℂ) / M) =
      header m M e * ramp m (δ * e^2) z.im := by
  let a := radial (scale M δ z) ‖(e : ℂ) / M‖
  have ha : max (z.im - δ * e^2) 0 = z.im * a := by
    unfold a radial scale
    rw [mul_max_of_nonneg _ _ z.im_pos.le,mul_zero,coe_im,
      norm_div,Complex.norm_natCast,Complex.norm_natCast]
    congr 1
    have hz := z.im_pos.ne'
    have hm : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
    field_simp
  rw [cut, raw, contractedRow, widthC_eq, coe_im, map_div₀, map_natCast, map_natCast,
    header,ramp,ha,Complex.ofReal_mul]
  dsimp only [a]
  rw [← inv_div (e : ℂ) (M : ℂ)]
  ring

lemma seed_at (m e : ℕ) (γ : SL(2, ℤ)) (p : Index)
    (hrow : ∀ k, row r p k = e * γ 1 k) (δ : ℝ) (z : ℍ) :
    header m M e * ramp m (δ * e^2) (γ • z).im =
      piece (m := m) .pair δ r z p / conj (denom γ z) ^ m := by
  have h : (e : ℂ) / M * denom γ z = lat r z p := by
    rw [ModularGroup.denom_apply, lat_row, hrow, hrow]
    push_cast
    ring
  rw [← seed m M e (γ • z) δ, piece, cutLat, cut, cut, raw, raw, radial_slash _ _ h,
    slash_contracted _ _ h, mul_div_assoc]

lemma continuous_piece_pair (m : ℕ) (δ : ℝ) (hr : r ≠ 0) (p : Index) :
    Continuous (fun z : ℍ => piece (m := m) .pair δ r z p) := by
  have cont : Continuous (fun z : ℍ => lat r z p) := by unfold lat; fun_prop
  have h (z : ℍ) : lat r z p ≠ 0 := (lat_bound hr p z.2).1
  have h' (z : ℍ) : lat r z p * conj (lat r z p) ≠ 0 :=
    mul_ne_zero (h z) (by simpa using h z)
  simp only [piece, cutLat, cut, raw, contractedRow, widthC, radial, scale, coe_im]
  fun_prop (disch := intro; first | exact h _ | exact h' _ | positivity)

lemma continuous_eis (m : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) :
    Continuous (fun z : ℍ => eis m r s z) := by
  simp_rw [eis_eq]
  exact (hol_diff m hr hs).continuousOn.comp_continuous continuous_coe (fun z => z.2)

lemma continuous_series_pair (m : ℕ) (hδ : 0 ≤ δ) (hr : r ≠ 0) (hs : s ≠ 0) :
    Continuous (fun z : ℍ => series (m := m) .pair δ r s z) := by
  have h := tlu (m := m) .pair hδ hr hs
  have h' := h.comp UpperHalfPlane.coe (t := Set.univ) (fun z _ => z.2) continuous_coe.continuousOn
  rw [tendstoLocallyUniformlyOn_univ] at h'
  refine h'.continuous (Eventually.frequently (Eventually.of_forall fun n => ?_))
  exact continuous_finsetSum n (fun p _ =>
    (continuous_piece_pair m δ hr p).sub (continuous_piece_pair m δ hs p))

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
