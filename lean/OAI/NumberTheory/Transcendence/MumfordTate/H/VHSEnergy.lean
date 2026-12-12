module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart
public import OAI.NumberTheory.Transcendence.Shared.Laplacian
import Mathlib.Analysis.Complex.Schwarz


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter Topology InnerProductSpace Laplacian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {M : Model V}

open scoped ComplexConjugate

namespace Model

variable (M : Model V)

/-- Real part of the polarization. -/
def r : V →L[ℝ] V →L[ℝ] ℝ := ContinuousLinearMap.compL ℝ V ℂ ℝ Complex.reCLM ∘L M.form

lemma r_apply (v w : V) : M.r v w = (M.h v w).re := rfl

lemma r_symm (v w : V) : M.r v w = M.r w v := by
  rw [r_apply, r_apply, ← M.symm.eq v w]
  simp

lemma r_phase {c : ℂ} (hc : ‖c‖ = 1) (v : V) : M.r (c • v) (c • v) = M.r v v := by
  simp [r_apply, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]

/-- Quadratic function associated to a map. -/
def sq (s : ℂ → V) (z : ℂ) : ℝ := M.r (s z) (s z)

variable {s : ℂ → V} {x : ℂ}

lemma c_sq (hc : ContDiffAt ℝ 2 s x) : ContDiffAt ℝ 2 (M.sq s) x :=
  ((M.r.contDiff.contDiffAt).comp _ hc).clm_apply hc

lemma lap_sq (hc : ContDiffAt ℝ 2 s x) (hn : M.r (s x) (Δ s x) = 0)
    (b : ℝ) (hd : ∀ e : ℂ, ‖e‖ = 1 →
      M.r (fderiv ℝ s x e) (fderiv ℝ s x e) = b) :
    Δ (M.sq s) x = 4 * b := by
  let p := Complex.orthonormalBasisOneI
  unfold sq
  rw [Lap.bilin p M.r hc hc, M.r_symm (Δ s x), hn]
  simp [fun i => hd (p i) (p.orthonormal.norm_eq_one i)]
  ring

end Model

namespace Energy

variable (F : ℂ → Flag M) (x : ℂ) (i : ℤ) (v : V)

/-- Displaced graph section, holomorphic. -/
def disp (z : ℂ) := (F x).graph (F z) i v - v

/-- Displacement from the fixed vector to its projection. -/
def diff (z : ℂ) := (F z).P i v - v

/-- Error between the projection and the holomorphic section; this vanishes at the anchor. -/
def err : ℂ → V := diff F i v - disp F x i v

def down : ℂ →L[ℂ] V := fderiv ℂ (disp F x i v) x
def up : ℂ →L[ℝ] V := fderiv ℝ (err F x i v) x

def stair (z : ℂ) := (F z).stair i v

lemma h_diff (z : ℂ) {w : V} (hw : w ∈ (F z).fil i) : M.h w (diff F i v z) = 0 := by
  rw [diff, map_sub, (F z).h_P v hw, sub_self]

lemma err_mem (z : ℂ) : err F x i v z ∈ (F z).fil i := by
  rw [err, Pi.sub_apply, diff, disp, sub_sub_sub_cancel_right]
  exact sub_mem ((F z).P_mem i v) ((F x).graph_mem ..)

@[simp] lemma err_anchor : err F x i v x = 0 := by simp [err, diff, disp]

lemma stair_lin :
    stair F i v =
      sg i • ((fun _ => M.r v v) + M.r v ∘ diff F i v) := by
  ext; simp [stair, Flag.stair, diff, M.r_apply]

lemma stair_sq :
    stair F i v =
      sg i • ((fun _ => M.r v v) +
        (M.sq (err F x i v) - M.sq (disp F x i v))) := by
  rw [stair_lin]
  congr 2
  ext z
  let d := diff F i v z
  let e := err F x i v z
  have he : M.r e d = 0 :=
    congrArg Complex.re (h_diff F i v z (err_mem F x i v z))
  have hp : M.r (d + v) d = 0 := by
    have hv : d + v ∈ (F z).fil i := by simpa [d, diff] using (F z).P_mem i v
    exact congrArg Complex.re (h_diff F i v z hv)
  have hd : disp F x i v z = d - e := (sub_sub_cancel _ _).symm
  change M.r v d = M.r e e - M.r (disp F x i v z) (disp F x i v z)
  rw [hd, map_sub M.r, sub_apply, map_sub, map_sub, M.r_symm d e, he]
  rw [map_add, add_apply] at hp
  linarith

end Energy

namespace Energy

variable {F : ℂ → Flag M} {x : ℂ}
  (hf : Horizontal (fun z => (F z).fil) x) (i : ℤ) (v : V)
include hf

lemma c_p :
    ContDiffAt ℝ 2 (fun z => ((F z).P i).restrictScalars ℝ) x :=
  (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.contDiffAt.comp _
    (hf.analyticAt_P i).contDiffAt

lemma c_diff : ContDiffAt ℝ 2 (diff F i v) x :=
  ((c_p hf i).clm_apply (contDiffAt_const (c := v))).sub contDiffAt_const

lemma a_disp : AnalyticAt ℂ (disp F x i v) x :=
  (hf.section_graph (F x).mem_hood i v).hol.sub analyticAt_const

lemma c_disp : ContDiffAt ℝ 2 (disp F x i v) x :=
  (a_disp hf i v).restrictScalars.contDiffAt

lemma c_err : ContDiffAt ℝ 2 (err F x i v) x :=
  (c_diff hf i v).sub (c_disp hf i v)

lemma d_disp (e : ℂ) : fderiv ℝ (disp F x i v) x e = down F x i v e :=
  DFunLike.congr_fun ((a_disp hf i v).differentiableAt.fderiv_restrictScalars ℝ) e

lemma d_diff (e : ℂ) : fderiv ℝ (diff F i v) x e = down F x i v e + up F x i v e := by
  rw [up, err, fderiv_sub ((c_diff hf i v).differentiableAt (by decide))
    ((c_disp hf i v).differentiableAt (by decide)), sub_apply, d_disp hf, add_sub_cancel]

lemma down_mem (e : ℂ) : down F x i v e ∈ (F x).grade (i - 1) := by
  rw [down]
  unfold disp
  rw [fderiv_sub_const]
  refine ⟨hf.fderiv_graph_mem (F x).mem_hood i v e, ?_⟩
  rw [sub_add_cancel]
  intro w hw
  rw [← (F x).h_P _ hw, hf.P_fderiv_graph (F x).mem_hood, map_zero]

lemma up_fil (e : ℂ) : up F x i v e ∈ (F x).fil i := by
  let P := fun z => ((F z).P i).restrictScalars ℝ
  have hi : err F x i v = fun z => P z (err F x i v z) :=
    funext fun z => ((F z).P_eq (err_mem F x i v z)).symm
  rw [up, hi, fderiv_clm_apply (c := P) ((c_p hf i).differentiableAt (by decide))
    ((c_err hf i v).differentiableAt (by decide))]
  simp
  exact (F x).P_mem ..

/-- Adjointness identity obtained by differentiating orthogonality. -/
lemma up_pair {s : ℂ → V} (hs : IsSection (fun z => (F z).fil) x i s) (e : ℂ) :
    M.h (s x) (up F x i v e) = -M.h (fderiv ℂ s x e) (diff F i v x) := by
  have he : (fun z => M.form (s z) (diff F i v z)) =ᶠ[𝓝 x] fun _ => 0 :=
    hs.mem.mono fun z hz => h_diff F i v z hz
  have hd := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) e
  rw [M.form.fderiv_of_bilinear (hs.hol.differentiableAt.restrictScalars ℝ)
    ((c_diff hf i v).differentiableAt (by decide)),
    hs.hol.differentiableAt.fderiv_restrictScalars ℝ, fderiv_fun_const] at hd
  change M.h (s x) (fderiv ℝ (diff F i v) x e) +
    M.h (fderiv ℂ s x e) (diff F i v x) = 0 at hd
  have hz : M.h (s x) (down F x i v e) = 0 :=
    (down_mem hf i v e).2 _ (by simpa using hs.mem.self_of_nhds)
  rw [d_diff hf, map_add, hz, zero_add] at hd
  exact eq_neg_of_add_eq_zero_left hd

lemma up_mem (e : ℂ) : up F x i v e ∈ (F x).grade i := by
  refine ⟨up_fil hf i v e, fun w hw => ?_⟩
  obtain ⟨s,hs,rfl,hd⟩ := hf.lift (i+1) w hw
  have hs' : IsSection (fun z => (F z).fil) x i s :=
    ⟨hs.hol, hs.mem.mono fun z hz => (F z).pos.anti (show i ≤ i + 1 by omega) hz⟩
  rw [up_pair hf i v hs', h_diff F i v x (by simpa using hd e), neg_zero]

lemma up_one (e : ℂ) : up F x i v e = conj e • up F x i v 1 := by
  refine (F x).eq_of_h (up_fil hf i v e)
    (Submodule.smul_mem _ _ (up_fil hf i v 1)) (fun w hw => ?_)
  obtain ⟨s,hs,rfl,_⟩ := hf.lift i w hw
  rw [map_smul, up_pair hf i v hs, up_pair hf i v hs, fderiv_eq_smul_deriv,
    M.h.map_smulₛₗ, LinearMap.smul_apply, fderiv_apply_one_eq_deriv, smul_neg]

lemma lap_err {e : ℂ} (he : ‖e‖ = 1) :
    Δ (M.sq (err F x i v)) x = 4 * M.r (up F x i v e) (up F x i v e) := by
  refine M.lap_sq (c_err hf i v) (by simp) _ fun d hd => ?_
  rw [← up, up_one hf i v d, up_one hf i v e,
    M.r_phase (by simpa), M.r_phase (by simpa)]

lemma lap_disp {e : ℂ} (he : ‖e‖ = 1) :
    Δ (M.sq (disp F x i v)) x = 4 * M.r (down F x i v e) (down F x i v e) := by
  have := FiniteDimensional.complete ℂ V
  have hz := (a_disp hf i v).harmonicAt.2.self_of_nhds
  refine M.lap_sq (c_disp hf i v) (by simp [hz]) _ fun d hd => ?_
  rw [d_disp hf]
  unfold down
  rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, M.r_phase hd, M.r_phase he]

lemma c_stair : ContDiffAt ℝ 2 (stair F i v) x := by
  rw [stair_lin]
  exact contDiffAt_const.smul (contDiffAt_const.add
    ((M.r v).contDiff.contDiffAt.comp _ (c_diff hf i v)))

lemma lap_stair {e : ℂ} (he : ‖e‖ = 1) :
    Δ (stair F i v) x =
      sg i * (4 * M.r (up F x i v e) (up F x i v e) -
        4 * M.r (down F x i v e) (down F x i v e)) := by
  have ca := M.c_sq (c_err hf i v)
  have cb := M.c_sq (c_disp hf i v)
  have cc : ContDiffAt ℝ 2 (M.sq (err F x i v) - M.sq (disp F x i v)) x := ca.sub cb
  rw [stair_sq F x, laplacian_smul,
    contDiffAt_const.laplacian_add cc, laplacian_const,
    ca.laplacian_sub cb, lap_err hf i v he, lap_disp hf i v he,
    Pi.zero_apply, zero_add, smul_eq_mul]
  exact contDiffAt_const.add cc

lemma d_stair (e : ℂ) :
    fderiv ℝ (stair F i v) x e =
      sg i * (M.r v (down F x i v e) + M.r v (up F x i v e)) := by
  have hd := (c_diff hf i v).differentiableAt (by decide)
  have hm := (M.r v).differentiableAt.comp x hd
  rw [stair_lin, fderiv_const_smul ((differentiableAt_const _).add hm),
    fderiv_add (differentiableAt_const _) hm, fderiv_fun_const,
    fderiv_comp x (M.r v).differentiableAt hd, (M.r v).fderiv]
  simp [d_diff hf]

omit hf in
lemma grade_bound (G : Flag M) {i : ℤ} (v : V) {w : V}
    (hw : w ∈ G.grade i) (c : ℝ) :
    4 * c * (sg i * M.r v w) ≤ c^2 * G.mass i v + sg i * (4 * M.r w w) := by
  have hn : c • G.Q i v - (2 : ℝ) • w ∈ G.grade i :=
    sub_mem (Submodule.smul_of_tower_mem _ _ (G.Q_mem _ _)) (Submodule.smul_of_tower_mem _ _ hw)
  have he : M.r (G.Q i v) w = M.r v w := congrArg Complex.re (G.h_Q' v hw)
  have h := G.grade_nonneg hn
  rw [← M.r_apply] at h
  simp only [map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, M.r_symm w (G.Q i v), he] at h
  rw [G.mass_Q, ← M.r_apply]
  linarith only [h]

lemma stair_bound (c : ℝ) {e : ℂ} (he : ‖e‖ = 1) :
    4 * c * fderiv ℝ (stair F i v) x e ≤
      c^2 * ((F x).mass (i-1) v + (F x).mass i v) + Δ (stair F i v) x := by
  rw [lap_stair hf i v he, d_stair hf]
  have ha := grade_bound (F x) v (down_mem hf i v e) (-c)
  rw [sg_prev] at ha
  linarith only [ha, grade_bound (F x) v (up_mem hf i v e) c]

end Energy

/-- Barrier potential. -/
def Flag.potential (G : Flag M) (v : V) : ℝ :=
  -(G.energy v ^ (-M.margin))

open Energy

namespace Horizontal

variable {F : ℂ → Flag M} {x : ℂ}
  (hf : Horizontal (fun z => (F z).fil) x) (v : V)

include hf

/-- The weighted energy potential is subharmonic along horizontal families. -/
lemma potential_good (hv : v ≠ 0) :
    Lap.Good (fun z => (F z).potential v) x := by
  let g (i : ℤ) := stair F i v + stair F (i+1) v
  let a (i : ℤ) := M.weight i • g i
  have hg i : ContDiffAt ℝ 2 (g i) x :=
    (c_stair hf i v).add (c_stair hf (i+1) v)
  have ha i : ContDiffAt ℝ 2 (a i) x := contDiffAt_const.smul (hg i)
  have hs : (fun z => (F z).energy v) = fun z => ∑ i ∈ M.steps, a i z := by
    simp [Flag.energy, Flag.mass_stair, a, g, stair, mul_add]
  have hc : ContDiffAt ℝ 2 (fun z => (F z).energy v) x := by
    rw [hs]; exact .sum fun i _ => ha i
  refine Lap.good_neg_rpow M.margin_pos.le hc ((F x).energy_pos hv) fun c e he => ?_
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ((F x).weighted_bound v)
    (sq_nonneg _)) le_rfl)
  rw [hs, Lap.sum (fun i _ => ha i),
    fderiv_fun_sum (fun i _ => (ha i).differentiableAt (by decide)),
    sum_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  unfold a
  rw [fderiv_const_smul ((hg i).differentiableAt (by decide)), laplacian_smul _ (hg i)]
  have h1 := c_stair hf i v
  have h2 := c_stair hf (i+1) v
  unfold g
  rw [h1.laplacian_add h2, fderiv_add (h1.differentiableAt (by decide))
    (h2.differentiableAt (by decide)), smul_apply, add_apply, smul_eq_mul, smul_eq_mul]
  have h := add_le_add (stair_bound hf i v c he) (stair_bound hf (i+1) v c he)
  rw [add_sub_cancel_right] at h
  linarith only [mul_le_mul_of_nonneg_left h (M.weight_pos hi).le]

end Horizontal

/-! ## Traps and the disc principle -/

namespace Flag

lemma potential_nonpos {v : V} (hv : v ≠ 0) (G : Flag M) : G.potential v ≤ 0 :=
  neg_nonpos.mpr (Real.rpow_nonneg (G.energy_pos hv).le _)

lemma continuous_potential {v : V} (hv : v ≠ 0) :
    Continuous (fun F : Flag M => F.potential v) :=
  ((continuous_energy continuous_id continuous_const).rpow_const
    (fun F => Or.inl (F.energy_pos hv).ne')).neg

open Metric

private structure Test (B : Flag M) where
  v : V
  ne : v ≠ 0
  t : ℝ
  at_center : B.potential v < t

variable {B : Flag M} {K : Set (Flag M)}

private lemma fence (hk : IsCompact K) (hn : K ∈ 𝓝 B) (hkh : K ⊆ B.hood) :
    ∃ S : Finset (Test B), ∀ G ∈ frontier K, ∃ p ∈ S, p.t < G.potential p.v := by
  let U (p : Test B) : Set (Flag M) := {G | p.t < G.potential p.v}
  have h : frontier K ⊆ ⋃ p, U p := by
    intro G hG
    have gh := hkh (hk.isClosed.frontier_subset hG)
    have ne : B ≠ G := fun e => hG.2 (e ▸ mem_interior_iff_mem_nhds.mpr hn)
    obtain ⟨v,hv,h⟩ := exists_lt_energy ne (hood_close gh)
    have p : B.potential v < G.potential v :=
      neg_lt_neg (Real.rpow_lt_rpow_of_neg (B.energy_pos hv) h (neg_neg_of_pos M.margin_pos))
    obtain ⟨t,ht,ht'⟩ := exists_between p
    exact Set.mem_iUnion.mpr ⟨⟨v,hv,t,ht⟩,ht'⟩
  have hfr := hk.of_isClosed_subset isClosed_frontier hk.isClosed.frontier_subset
  obtain ⟨S,hS⟩ := hfr.elim_finite_subcover U
    (fun p => isOpen_lt continuous_const (continuous_potential p.ne)) h
  exact ⟨S, fun _ hG => let ⟨p,hp,pg⟩ := Set.mem_iUnion₂.mp (hS hG); ⟨p,hp,pg⟩⟩

/-- Closed under filling horizontal punctured discs. -/
def Trap (A : Set (Flag M)) : Prop :=
  ∀ (R : ℝ) (F : ℂ → Flag M),
    (∀ z, z ≠ 0 → ‖z‖ ≤ R → Horizontal (fun t => (F t).fil) z) →
    (∀ z, ‖z‖ = R → F z ∈ A) →
    ∀ z, z ≠ 0 → ‖z‖ ≤ R → F z ∈ A

private lemma preconn_punct {R : ℝ} (hR : 0 < R) :
    IsPreconnected {z : ℂ | z ≠ 0 ∧ ‖z‖ ≤ R} := by
  have he : Complex.exp '' {z : ℂ | z.re ≤ Real.log R} = {z : ℂ | z ≠ 0 ∧ ‖z‖ ≤ R} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨Complex.exp_ne_zero _, (Complex.norm_exp w).trans_le
        ((Real.le_log_iff_exp_le hR).mp hw)⟩
    · rintro ⟨hn,hm⟩
      exact ⟨_, (Complex.log_re z).trans_le (Real.log_le_log (norm_pos_iff.mpr hn) hm),
        Complex.exp_log hn⟩
  rw [← he]
  exact (convex_halfSpace_le Complex.reCLM.isLinear _).isPreconnected.image _
    Complex.continuous_exp.continuousOn

lemma exists_trap {U : Set (Flag M)} (hu : U ∈ 𝓝 B) :
    ∃ A ∈ 𝓝 B, IsCompact A ∧ A ⊆ U ∧ Trap A := by
  obtain ⟨K,⟨hn,hk⟩,hku⟩ := (compact_basis_nhds B).mem_iff.mp
    (inter_mem hu B.hood_mem_nhds)
  obtain ⟨S,hS⟩ := fence hk hn (hku.trans Set.inter_subset_right)
  let L : Set (Flag M) := {G | ∀ p ∈ S, G.potential p.v ≤ p.t}
  have hL : IsClosed L := by
    unfold L
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le (continuous_potential p.ne) continuous_const
  have Ln : L ∈ 𝓝 B := (eventually_all_finite S.finite_toSet).mpr fun p _ =>
    (continuous_potential p.ne).continuousAt.eventually (ge_mem_nhds p.at_center)
  refine ⟨K ∩ L, inter_mem hn Ln, hk.inter_right hL, fun _ h => (hku h.1).1, ?_⟩
  intro R F hf hb z hz hzR
  let D : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ ≤ R}
  have hR := (norm_pos_iff.mpr hz).trans_le hzR
  have hd : IsPreconnected (F '' D) :=
    (preconn_punct hR).image _ fun _ h => (hf _ h.1 h.2).continuousAt.continuousWithinAt
  have hsub : F '' D ⊆ L := by
    rintro _ ⟨w,hw,rfl⟩ p hp
    exact Lap.punct_max
      (fun t ht htR => ⟨(hf t ht htR).potential_good p.v p.ne, potential_nonpos p.ne _⟩)
      (fun t ht => (hb t ht).2 p hp) hw.1 hw.2
  have hl : L ⊆ interior K ∪ Kᶜ := by
    intro G hG
    by_cases h : G ∈ interior K
    · exact Or.inl h
    right
    intro hg
    obtain ⟨p,hp,pg⟩ := hS G ⟨subset_closure hg,h⟩
    exact pg.not_ge (hG p hp)
  have hzD : F z ∈ F '' D := ⟨z,⟨hz,hzR⟩,rfl⟩
  rcases hd.subset_or_subset isOpen_interior hk.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) (hsub.trans hl) with good|bad
  · exact ⟨interior_subset (good hzD), hsub hzD⟩
  · obtain ⟨w,hw⟩ := exists_norm_eq ℂ hR.le
    exact (bad ⟨w, ⟨norm_pos_iff.mp (hw.symm ▸ hR),hw.le⟩, rfl⟩ (hb w hw).1).elim

/-- Small circle control via a bounded injective holomorphic chart. -/
private lemma circle_small {X : Type*} [TopologicalSpace X] {x : X} {K U : Set X}
    (hk : IsCompact K) (hx : x ∈ K) (hu : IsOpen U) (xu : x ∈ U)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : X → E}
    (hg : ContinuousOn g K) (inj : Set.InjOn g K) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ d > 0, ∀ f : ℂ → X, f 0 = x → Set.MapsTo f (ball 0 d) K →
      DifferentiableOn ℂ (g ∘ f) (ball 0 d) → ∀ z, ‖z‖ = ρ * d → f z ∈ U := by
  have hcon : Continuous (fun y => dist y (g x)) := by fun_prop
  obtain ⟨C,hC⟩ := hk.bddAbove_image (hcon.comp_continuousOn hg)
  have cl : IsClosed (g '' (K \ U)) :=
    ((hk.diff hu).image_of_continuousOn (hg.mono Set.sdiff_subset)).isClosed
  have miss : g x ∉ g '' (K \ U) := by
    rintro ⟨y,⟨yk,yu⟩,e⟩
    exact yu ((inj yk hx e).symm ▸ xu)
  obtain ⟨ε,hε,se⟩ := Metric.isOpen_iff.mp cl.isOpen_compl _ miss
  have hc : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), C * ρ < ε :=
    ((show Continuous (C * ·) by fun_prop).continuousWithinAt).eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨ρ,hρ,hρ'⟩ := (hc.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one))).exists
  refine ⟨ρ,hρ', ?_⟩
  intro d hd f f0 hm hol z hz
  have f0' : (g ∘ f) 0 = g x := congrArg g f0
  have hmap : Set.MapsTo (g ∘ f) (ball 0 d) (closedBall ((g ∘ f) 0) C) := by
    rw [f0']
    intro w hw
    rw [mem_closedBall]
    exact hC (Set.mem_image_of_mem _ (hm hw))
  have hin : z ∈ ball 0 d := by simpa [hz] using mul_lt_of_lt_one_left hd hρ'.2
  have dlt := Complex.dist_le_div_mul_dist_of_mapsTo_ball hol hmap hin
  rw [f0', dist_zero_right, hz, show C / d * (ρ * d) = C * ρ by field_simp] at dlt
  by_contra h
  exact se (mem_ball.mpr (dlt.trans_lt hρ)) ⟨f z,⟨hm hin,h⟩,rfl⟩

/-- Before first exit from a compact chart, a test potential stays small
on a circle of radius a fixed small fraction of the tested radius, by Schwarz. Hence
also (slightly less) small at the tested radius, if that's sufficiently small. -/
private lemma pre_exit {R : ℝ} (hR : 0 < R) (hk : IsCompact K)
    (hx : B ∈ K) (hkh : K ⊆ B.hood) (p : Test B) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ F : ℂ → Flag M, F 0 = B →
      (∀ z, ‖z‖ ≤ R → Horizontal (fun t => (F t).fil) z) →
      Set.MapsTo F (ball 0 d) K →
      ∀ z, ‖z‖ = d → (F z).potential p.v < p.t := by
  obtain ⟨A,hA,hA'⟩ := exists_between p.at_center
  have u : IsOpen {G : Flag M | G.potential p.v < A} :=
    isOpen_lt (continuous_potential p.ne) continuous_const
  obtain ⟨ρ,⟨ρ0,ρ1⟩,small⟩ := circle_small hk hx u hA (B.continuousOn_chart.mono hkh)
    (B.chart_injOn.mono hkh)
  filter_upwards [Lap.tiny 0 hA' ρ0 ρ1.le hR, Ioc_mem_nhdsGT hR] with d tiny dd
  intro F h0 hf hm
  have hd : DifferentiableOn ℂ (B.chart ∘ F) (ball 0 d) := fun w hw =>
    ((hf w (by simpa using (mem_ball.mp hw).le.trans dd.2)).analyticAt_chart
      (hkh (hm hw))).differentiableAt.differentiableWithinAt
  exact tiny (fun z => (F z).potential p.v)
    (fun z hz => ⟨(hf z hz).potential_good p.v p.ne, potential_nonpos p.ne _⟩)
    (fun z hz => le_of_lt (small d dd.1 F h0 hm hd z hz))

/-- First exit lemma. -/
private lemma no_exit {X : Type*} [TopologicalSpace X] {f : ℂ → X} {K : Set X}
    (hk : IsClosed K) {R : ℝ} (hc : ContinuousOn f (closedBall 0 R))
    (h0 : f 0 ∈ interior K)
    (avoid : ∀ w, 0 < ‖w‖ → ‖w‖ ≤ R → Set.MapsTo f (ball 0 ‖w‖) K → f w ∉ frontier K) :
    Set.MapsTo f (closedBall 0 R) K := by
  intro z hz
  by_contra h
  have cb := hc.preimage_isClosed_of_isClosed isClosed_closedBall
    (isOpen_interior (s := K)).isClosed_compl
  have kb := (isCompact_closedBall _ _).of_isClosed_subset cb Set.inter_subset_left
  obtain ⟨w,⟨hw,wb⟩,hmin⟩ := kb.exists_isMinOn
    ⟨z,hz,fun hz' => h (interior_subset hz')⟩ continuous_norm.continuousOn
  have pw : 0 < ‖w‖ := norm_pos_iff.mpr (by rintro rfl; exact wb h0)
  have bw : ‖w‖ ≤ R := by simpa using hw
  have sub : ball 0 ‖w‖ ⊆ closedBall 0 R ∩ f ⁻¹' K := by
    intro y hy
    have ly : ‖y‖ < ‖w‖ := by simpa using hy
    have by' : y ∈ closedBall 0 R := by simpa using ly.le.trans bw
    refine ⟨by', interior_subset (s := K) (by_contra fun bad => ?_)⟩
    exact ly.not_ge (hmin ⟨by',bad⟩)
  have csub := closure_minimal sub (hc.preimage_isClosed_of_isClosed isClosed_closedBall hk)
  rw [closure_ball _ pw.ne'] at csub
  have wk : f w ∈ K := (csub (by simp : w ∈ closedBall 0 ‖w‖)).2
  exact avoid w pw bw (fun _ hy => (sub hy).2) ⟨subset_closure wk, wb⟩

/-- Disc principle: equicontinuity at the center. -/
lemma disc {R : ℝ} (hR : 0 < R) {U : Set (Flag M)} (hu : U ∈ 𝓝 B) :
    ∃ δ > (0 : ℝ), ∀ F : ℂ → Flag M, F 0 = B →
      (∀ z, ‖z‖ ≤ R → Horizontal (fun t => (F t).fil) z) →
      ∀ z, ‖z‖ ≤ δ → F z ∈ U := by
  obtain ⟨K,⟨hn,hk⟩,hku⟩ := (compact_basis_nhds B).mem_iff.mp
    (inter_mem hu B.hood_mem_nhds)
  have kh := hku.trans Set.inter_subset_right
  obtain ⟨S,hS⟩ := fence hk hn kh
  obtain ⟨r,hr,small⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    ((eventually_all_finite S.finite_toSet).mpr fun p _ =>
      pre_exit hR hk (mem_of_mem_nhds hn) kh p)
  obtain ⟨δ,d0,dlt⟩ := exists_between (lt_min hR hr)
  rw [lt_min_iff] at dlt
  refine ⟨δ,d0,?_⟩
  intro F f0 hf z hz
  have hc : ContinuousOn F (closedBall 0 δ) := fun w hw =>
    (hf w (le_trans (by simpa using hw) dlt.1.le)).continuousAt.continuousWithinAt
  have h0 : F 0 ∈ interior K := by rw [f0, mem_interior_iff_mem_nhds]; exact hn
  have hz' : z ∈ closedBall 0 δ := by simpa
  refine (hku (no_exit hk.isClosed hc h0 ?_ hz')).1
  intro w hw hw' m bd
  obtain ⟨p,hp,hpw⟩ := hS _ bd
  exact hpw.asymm (small ⟨hw,hw'.trans_lt dlt.2⟩ p hp F f0 hf m w rfl)

end Flag

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev HAt (F : E → Flag M) (x : E) : Prop :=
  Horizontal (fun y => (F y).fil) x

/-- Horizontal test along lines. -/
def LineAt (F : E → Flag M) (x : E) : Prop :=
  ∀ v : E, Horizontal (fun t : ℂ => (F (x + t • v)).fil) 0

omit [FiniteDimensional ℂ V] in
lemma line_hAt {F : E → Flag M} {x v : E} {t : ℂ} (h : LineAt F (x + t • v)) :
    HAt (fun z : ℂ => F (x + z • v)) t := by
  have ht : Horizontal (fun u : ℂ => (F (x + t • v + u • v)).fil) (t - t) := by
    rw [sub_self]; exact h v
  refine (Horizontal.comp (φ := fun z => z - t) ht
    (analyticAt_id.sub analyticAt_const)).congr ?_
  exact Eventually.of_forall fun z => by simp [add_assoc, ← add_smul]

omit [FiniteDimensional ℂ V] in
lemma Horizontal.lineAt {F : E → Flag M} {x : E} (h : HAt F x) : LineAt F x := by
  intro v
  have h0 : HAt F (x + (0:ℂ) • v) := by simpa
  exact Horizontal.comp (φ := fun z : ℂ => x + z • v) h0
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const))

variable (E) in
lemma Flag.radius {B : Flag M} {U : Set (Flag M)} (hu : U ∈ 𝓝 B) :
    ∃ δ > (0 : ℝ), ∀ (F : E → Flag M) (x : E) (R : ℝ),
      F x = B → (∀ y, dist y x ≤ R → LineAt F y) →
      ∀ y, dist y x ≤ R * δ → F y ∈ U := by
  obtain ⟨δ,hδ,h⟩ := Flag.disc zero_lt_one hu
  refine ⟨δ,hδ,?_⟩
  intro F x R hx hf y hy
  let v := (δ:ℂ)⁻¹ • (y - x)
  have hv : ‖v‖ ≤ R := by
    rw [dist_eq_norm] at hy
    rwa [show v = _ from rfl, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le,
      inv_mul_le_iff₀ hδ, mul_comm]
  have hy' : x + (δ:ℂ) • v = y := by simp [v, hδ.ne']
  rw [← hy']
  refine h (fun z : ℂ => F (x + z • v)) (by simpa) ?_ _ (by simp [abs_of_pos hδ])
  intro z hz
  apply line_hAt (hf _ _)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hv

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
