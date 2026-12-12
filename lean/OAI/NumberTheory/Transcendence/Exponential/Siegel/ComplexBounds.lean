module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Two complex analytic bounds

* Analytic jets can be killed with (degree + 1)^(dimension)
  linear constraints, for use with the Schwarz lemma.
* Half-plane maximum principle for polynomial growth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Metric Set Filter Topology

section Jet

variable {d : ℕ}

def jetMonomial (n : ℕ) (a : Fin d → Fin (n+1)) (x : Fin d → ℂ) : ℂ :=
  ∏ i, x i ^ (a i).val

def jetSpace (d n : ℕ) : Submodule ℂ ((Fin d → ℂ) → ℂ) :=
  Submodule.span ℂ (range (jetMonomial n))

instance (d n : ℕ) : FiniteDimensional ℂ (jetSpace d n) :=
  FiniteDimensional.span_of_finite _ (finite_range _)

lemma jet_dim (d n : ℕ) : Module.finrank ℂ (jetSpace d n) ≤ (n+1)^d := by
  simpa using! finrank_range_le_card (R := ℂ) (jetMonomial (d := d) n)

lemma prod_mem_jet {n m : ℕ} (h : m ≤ n) (w : Fin m → Fin d) :
    (fun x => ∏ i, x (w i)) ∈ jetSpace d n := by
  let t j := Finset.univ.filter fun i => w i = j
  let a (j) : Fin (n+1) := ⟨(t j).card, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simpa))⟩
  refine Submodule.subset_span ⟨a, ?_⟩
  funext x
  rw [jetMonomial, ← Finset.prod_fiberwise _ w]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [show (a j).val = (t j).card from rfl, ← Finset.prod_const]
  exact Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])

lemma multilinear_mem_jet {n m : ℕ} (h : m ≤ n) (L : (Fin d → ℂ) [×m]→L[ℂ] ℂ) :
    (fun x => L (fun _ => x)) ∈ jetSpace d n := by
  let e (j : Fin d) : Fin d → ℂ := Pi.single j 1
  convert Submodule.sum_mem (jetSpace d n)
    (fun w (_ : w ∈ Finset.univ) => (jetSpace d n).smul_mem (L (fun i => e (w i))) (prod_mem_jet h w)) using 1
  funext x
  have hx : x = ∑ j, x j • e j := by funext k; simp [e,Pi.single_apply]
  conv_lhs => rw [hx, L.map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [L.map_smul_univ]
  simp [mul_comm]

open Asymptotics

lemma jet_approx {f : (Fin d → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    ∃ j : jetSpace d n,
      (fun x => f x - j.val x) =O[𝓝 0] (fun x => ‖x‖ ^ (n+1)) := by
  obtain ⟨p,hp⟩ := hf
  have hm := (jetSpace d n).sum_mem (fun m (hm : m ∈ Finset.range (n+1)) =>
    multilinear_mem_jet (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (p m))
  exact ⟨⟨_,hm⟩, by simpa [FormalMultilinearSeries.partialSum, Finset.sum_apply] using
    hp.isBigO_sub_partialSum_pow (n+1)⟩

/-- Kill jets for simultaneous analytic functions (at several centers). -/
lemma kill_jets {ι σ : Type*} [Fintype ι] [Fintype σ]
    (f : ι → σ → (Fin d → ℂ) → ℂ)
    (hf : ∀ i s, AnalyticAt ℂ (f i s) 0)
    {n : ℕ} (hn : Fintype.card σ * (n+1)^d < Fintype.card ι) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ s,
      (fun x => ∑ i, c i * f i s x) =O[𝓝 0] (fun x => ‖x‖ ^ (n+1)) := by
  choose j hj using fun i s => jet_approx (hf i s) n
  have hl : ¬LinearIndependent ℂ j := fun h =>
    hn.not_ge (h.fintype_card_le_finrank.trans (by
      simpa [Module.finrank_pi_fintype] using Nat.mul_le_mul_left (Fintype.card σ) (jet_dim d n)))
  obtain ⟨c,hc,hne⟩ := Fintype.not_linearIndependent_iff.mp hl
  refine ⟨c, Function.ne_iff.mpr hne, fun s => ?_⟩
  have hz (x) : ∑ i, c i * (j i s).val x = 0 := by
    simpa [Finset.sum_apply] using
      congrArg (fun k : σ → jetSpace d n => (k s).val x) hc
  have he : (∑ i, fun x => c i * (f i s x - (j i s).val x)) =
      (fun x => ∑ i, c i * f i s x) := by
    funext x
    simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, hz, sub_zero]
  rw [← he]
  exact IsBigO.sum (s := Finset.univ) (fun i _ => (hj i s).const_mul_left (c i))

lemma jet_schwarz {f : (Fin d → ℂ) → ℂ} {R b : ℝ} {n : ℕ}
    (hd : AnalyticOnNhd ℂ f (ball 0 R))
    (hf : f =O[𝓝 0] (fun x => ‖x‖ ^ (n+1)))
    (hb : ∀ x ∈ ball 0 R, ‖f x‖ ≤ b) {x} (hx : x ∈ ball 0 (R/2)) :
    ‖f x‖ ≤ b * (1/2)^(n+1) := by
  obtain ⟨_,_,hc⟩ := hf.exists_pos
  have hz : f 0 = 0 := by simpa using hc.bound.self_of_nhds
  have ho : f =o[𝓝 0] (fun x => ‖x‖ ^ n) :=
    hf.trans_isLittleO ((isLittleO_pow_pow n.lt_succ_self).comp_tendsto
      (by simpa using (tendsto_id (x := 𝓝 (0 : Fin d → ℂ))).norm))
  have hR : 0 < R := by linarith [nonempty_ball.mp ⟨_,hx⟩]
  have hh := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd.differentiableOn
    (R₂ := b) (fun y hy => by simpa [hz] using hb y hy) (n := n) (by simpa [hz])
    (ball_subset_ball (half_le_self hR.le) hx)
  rw [hz, dist_zero_right] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ?_ _) ((norm_nonneg _).trans (hb 0 (mem_ball_self hR))))
  rw [div_le_iff₀ hR]
  linarith [mem_ball.mp hx]

end Jet

section HalfPlane

/-- Polynomial growth to infinity on the closed upper half-plane. -/
def UpGrowth (f : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ z : ℂ, 0 ≤ z.im → 1 ≤ ‖z‖ → ‖f z‖ ≤ c * ‖z‖ ^ n

namespace UpGrowth

variable {f g : ℂ → ℂ}

lemma of_bound {b : ℝ} (h : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ b) : UpGrowth f :=
  ⟨0, b, (norm_nonneg _).trans (h 0 (by simp)), fun z hz _ => by simpa using h z hz⟩

lemma const (a : ℂ) : UpGrowth (fun _ => a) := of_bound (fun _ _ => le_rfl)

lemma id : UpGrowth (fun z => z) := ⟨1,1,zero_le_one,by simp⟩

lemma mul (hf : UpGrowth f) (hg : UpGrowth g) : UpGrowth (fun z => f z * g z) := by
  obtain ⟨n,b,hb,hf⟩ := hf
  obtain ⟨m,c,hc,hg⟩ := hg
  refine ⟨n+m,b*c,mul_nonneg hb hc, fun z hz h => ?_⟩
  rw [pow_add, mul_mul_mul_comm b c, norm_mul]
  exact mul_le_mul (hf z hz h) (hg z hz h) (norm_nonneg _) (by positivity)

lemma add (hf : UpGrowth f) (hg : UpGrowth g) : UpGrowth (fun z => f z + g z) := by
  obtain ⟨n,b,hb,hf⟩ := hf
  obtain ⟨m,c,hc,hg⟩ := hg
  refine ⟨max n m,b+c,add_nonneg hb hc, fun z hz h => ?_⟩
  rw [add_mul]
  refine (norm_add_le ..).trans ((add_le_add (hf z hz h) (hg z hz h)).trans ?_)
  gcongr
  · exact le_max_left ..
  · exact le_max_right ..

lemma pow (hf : UpGrowth f) (n : ℕ) : UpGrowth (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, UpGrowth (f i)) :
    UpGrowth (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const 0
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa [hi] using h.1.add (ih h.2)

lemma prod {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, UpGrowth (f i)) :
    UpGrowth (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const 1
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa [hi] using h.1.mul (ih h.2)

private lemma maximum_aux {b R : ℝ} {z : ℂ} (hz : 0 ≤ z.im) (hr : ‖z‖ ≤ R)
    (ha : ∀ w : ℂ, 0 ≤ w.im → AnalyticAt ℂ f w)
    (h : ∀ t : ℝ, ‖f t‖ ≤ b)
    (he : ∀ w : ℂ, 0 ≤ w.im → R ≤ ‖w‖ → ‖f w‖ ≤ b) : ‖f z‖ ≤ b := by
  let K := {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}
  have hc : IsClosed K := (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le continuous_norm continuous_const)
  have hb : Bornology.IsBounded K :=
    (isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset (fun w hw => by simpa using hw.2)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hb _ _ (subset_closure ⟨hz,hr⟩)
  · apply DifferentiableOn.diffContOnCl
    rw [hc.closure_eq]
    exact fun w hw => (ha w hw.1).differentiableAt.differentiableWithinAt
  · intro w hw
    rcases (hc.frontier_subset hw).1.eq_or_lt with him|him
    · rw [← show (w.re : ℂ) = w from Complex.ext rfl him]
      exact h _
    refine he w him.le (le_of_not_gt fun hlt => hw.2 (mem_interior_iff_mem_nhds.mpr ?_))
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds him),
      continuous_norm.continuousAt.eventually (gt_mem_nhds hlt)] with w hw hw'
    exact ⟨le_of_lt hw, le_of_lt hw'⟩

open Complex (I)

private def damp (t : ℝ) (w : ℂ) := 1 - I * t * w

private lemma damp_one {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : 0 ≤ w.im) :
    1 ≤ ‖damp t w‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simpa [damp] using mul_nonneg ht.le hw

private lemma damp_bound {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : 0 ≤ w.im) :
    t * ‖w‖ ≤ ‖damp t w‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [damp, Complex.normSq_apply]
  linarith [mul_nonneg ht.le hw]

/-- Half-plane maximum principle. -/
lemma maximum (hg : UpGrowth f)
    (ha : ∀ z : ℂ, 0 ≤ z.im → AnalyticAt ℂ f z)
    {b : ℝ} (h : ∀ x : ℝ, ‖f x‖ ≤ b) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖f z‖ ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hbc
  have hc : 0 < c := ((norm_nonneg _).trans (h 0)).trans_lt hbc
  obtain ⟨n,a,ha0,hg⟩ := hg
  have hcont : Continuous (fun t => c * ‖damp t z‖ ^ (n+1)) := by unfold damp; fun_prop
  have hlim : Tendsto (fun t => c * ‖damp t z‖ ^ (n+1)) (𝓝[>] 0) (𝓝 c) := by
    simpa [damp] using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  let R := max ‖z‖ (max 1 (a / (c * t^(n+1))))
  have hp (w : ℂ) (hw : 0 ≤ w.im) := zero_lt_one.trans_le (damp_one ht hw)
  have iff (w : ℂ) (hw : 0 ≤ w.im) :
      ‖f w / damp t w ^ (n+1)‖ ≤ c ↔ ‖f w‖ ≤ c * ‖damp t w‖ ^ (n+1) := by
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (hp w hw) _)]
  apply (iff z hz).mp
  refine maximum_aux hz (show ‖z‖ ≤ R from le_max_left ..)
    (f := fun w => f w / damp t w ^ (n+1)) ?_ ?_ ?_
  · intro w hw
    exact (ha w hw).div ((analyticAt_const.sub
      (analyticAt_const.mul analyticAt_id)).pow _)
      (pow_ne_zero _ (norm_pos_iff.mp (hp w hw)))
  · intro x
    exact (iff x le_rfl).mpr (((h x).trans hbc.le).trans
      (le_mul_of_one_le_right hc.le (one_le_pow₀ (damp_one ht le_rfl))))
  · intro w hw hR
    obtain ⟨h1,h2⟩ := max_le_iff.mp (max_le_iff.mp hR).2
    apply (iff w hw).mpr
    calc
      _ ≤ a * ‖w‖ ^ n := hg w hw h1
      _ ≤ (‖w‖ * (c * t ^ (n+1))) * ‖w‖ ^ n :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp h2) (by positivity)
      _ = c * (t * ‖w‖) ^ (n+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (damp_bound ht hw) _) hc.le

end UpGrowth

end HalfPlane

end OAI.NumberTheory.Transcendence.Exponential.Siegel
