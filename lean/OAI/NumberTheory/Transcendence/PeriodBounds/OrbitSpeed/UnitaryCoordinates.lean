module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitDisplacement
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.UnitaryMatrices
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Coordinates for playing SU

The chart at the identity, exponential, and orbit bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open scoped Matrix.Norms.Frobenius ComplexConjugate Topology
open Filter NormedSpace

namespace CyclicCoordinates

def lift : SUPlane →L[ℝ] Two :=
  ({ toFun := fun v => twoByTwo ⟨0, v.2⟩ v.1 (conj v.1) ⟨0, -v.2⟩
     map_add' := by
       intros; apply Matrix.ext; rintro (_|_) (_|_) <;> apply Complex.ext <;> simp [twoByTwo,add_comm]
     map_smul' := by
       intros; apply Matrix.ext; rintro (_|_) (_|_) <;> apply Complex.ext <;> simp [twoByTwo]
    } : SUPlane →ₗ[ℝ] Two).toContinuousLinearMap

lemma read_lift (v : SUPlane) : suCoord (lift v) = v := Prod.ext rfl rfl
lemma read_one : suCoord 1 = 0 := Prod.ext rfl rfl

def root (v : SUPlane) := 1 + ‖v.1‖ ^ 2 - v.2 ^ 2

def play (v : SUPlane) : Two :=
  lift v + √(root v) • (1 : Two)

lemma root_zero : root 0 = 1 := by simp [root]

lemma play_zero : play 0 = 1 := by simp [play, root_zero]

lemma play_eq (v : SUPlane) :
    play v = twoByTwo ⟨√(root v), v.2⟩ v.1 (conj v.1) ⟨√(root v), -v.2⟩ := by
  apply Matrix.ext; rintro (_|_) (_|_) <;> apply Complex.ext <;> simp [play, lift, twoByTwo]

lemma read_play (v : SUPlane) : suCoord (play v) = v := by
  rw [play, map_add, map_smul, read_lift, read_one]
  simp

open scoped ContDiff

lemma root_smooth : ContDiffAt ℝ ω root 0 :=
  (contDiffAt_const.add (contDiffAt_fst.norm_sq (𝕜 := ℝ))).sub (contDiffAt_snd.pow _)

lemma play_smooth : ContDiffAt ℝ ω play 0 :=
  lift.contDiff.contDiffAt.add ((root_smooth.sqrt (by simp [root_zero])).smul contDiffAt_const)

lemma play_deriv : HasFDerivAt play lift 0 := by
  have d : HasFDerivAt (𝕜 := ℝ) root 0 0 := by
    simpa using! (((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (0 : SUPlane)).add hasFDerivAt_fst.norm_sq).sub
      (hasFDerivAt_snd.pow 2))
  have h : HasFDerivAt play (lift + 0) 0 := by
    simpa [-add_zero] using! lift.hasFDerivAt.add ((d.sqrt (by simp [root_zero])).smul_const (1 : Two))
  rwa [add_zero] at h

lemma play_valid : ∀ᶠ v in 𝓝 0, play v ∈ special := by
  filter_upwards [root_smooth.continuousAt.eventually
    (lt_mem_nhds (show 0 < root 0 by simp [root_zero]))] with v hv
  rw [play_eq]
  apply (two_special _ _).mpr
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, ← sq, Real.sq_sqrt hv.le]
  unfold root
  ring

lemma play_read : ∀ᶠ g in 𝓝 1, g ∈ special → play (suCoord g) = g := by
  have ct : Continuous (fun g : Two => (g false false).re) := by fun_prop
  filter_upwards [ct.continuousAt.eventually
    (lt_mem_nhds (show 0 < ((1 : Two) false false).re by simp))]
    with g hp hg
  have zz : √(root (suCoord g)) = (g false false).re := by
    convert Real.sqrt_sq hp.le using 2
    have h := (special_coord hg).2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    change 1 + ‖g false true‖ ^ 2 - (g false false).im ^ 2 = _
    linarith
  rw [play_eq, zz]
  exact (special_coord hg).1

lemma exp_valid (v : SUPlane) : exp (lift v) ∈ special := by
  let c := fun t : ℝ => play (t • v)
  have h : HasDerivAt c (lift v) 0 := by
    have a : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const v
    exact HasFDerivAt.comp_hasDerivAt _ (by simpa using! play_deriv) a
  have cl : IsClosed special :=
    (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop)))
  refine cl.mem_of_tendsto (lie_product h (by simp [c,play_zero])) ?_
  have pw {g} (hg : g ∈ special) (n : ℕ) : g ^ n ∈ special := by
    induction n with
    | zero => simpa using special_one
    | succ n ih => rw [pow_succ]; exact special_mul ih hg
  have t : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • v) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ) |>.smul_const v
  exact (t.eventually play_valid).mono fun n hn => pw hn n

lemma exp_valid' (v : SUPlane) (t : ℝ) : exp (t • lift v) ∈ special := by
  rw [← map_smul]
  exact exp_valid _

def button (v : SUPlane) := suCoord (exp (lift v))

lemma button_zero : button 0 = 0 := by simp [button, read_one]

lemma button_map :
    Filter.map button (𝓝 0) = 𝓝 0 := by
  have d : HasStrictFDerivAt button
      (ContinuousLinearEquiv.refl ℝ SUPlane : SUPlane →L[ℝ] SUPlane) 0 := by
    have t : HasStrictFDerivAt exp (ContinuousLinearMap.id ℝ Two) (lift 0) := by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero
    convert! suCoord.hasStrictFDerivAt.comp _ (t.comp _ lift.hasStrictFDerivAt) using 1
  rw [d.map_nhds_eq_of_equiv, button_zero]

lemma beat {p : Two → Prop} (h : ∀ᶠ v in 𝓝 0, p (exp (lift v))) :
    ∀ᶠ g in 𝓝 1, g ∈ special → p g := by
  have t : Tendsto (fun v => exp (lift v)) (𝓝 0) (𝓝 1) := by
    simpa using! (show ContinuousAt (fun v => exp (lift v)) 0 by fun_prop).tendsto
  have ok : ∀ᶠ v in 𝓝 0, p (play v) := by
    rw [← button_map, eventually_map]
    filter_upwards [h, t.eventually play_read] with v hv e
    simpa [button, e (exp_valid v)] using hv
  have t' : Tendsto suCoord (𝓝 1) (𝓝 0) := by
    rw [← read_one]
    exact suCoord.continuous.continuousAt
  filter_upwards [play_read, t'.eventually ok] with g e h hg
  rwa [e hg] at h

end CyclicCoordinates

section Dot
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "F" => Matrix ι ι ℂ

structure Dot (S : Set F) (g : ℂ → F) (L : ℂ →L[ℝ] F) : Prop where
  ok : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ S
  base : g 0 = 1
  smooth : ContDiffAt ℝ ω g 0
  jet : HasFDerivAt g L 0

lemma Dot.gl (L : ℂ →L[ℝ] F) :
    Dot general (fun z => 1 + L z) L where
  ok := by
    have d : Tendsto (fun z => 1 + L z) (𝓝 0) (𝓝 1) := by
      simpa using! (L.continuous.tendsto 0).const_add 1
    exact d.eventually (vet_thick vet_one)
  base := by simp
  smooth := contDiffAt_const.add L.contDiff.contDiffAt
  jet := L.hasFDerivAt.const_add 1

lemma Dot.su (L : ℂ →L[ℝ] SUPlane) :
    Dot special (CyclicCoordinates.play ∘ L) (CyclicCoordinates.lift.comp L) where
  ok := L.continuous.continuousAt.eventually (by rw [map_zero]; exact CyclicCoordinates.play_valid)
  base := by simp [CyclicCoordinates.play_zero]
  smooth := (show ContDiffAt ℝ ω CyclicCoordinates.play (L 0) by rw [map_zero]; exact CyclicCoordinates.play_smooth).comp
    _ L.contDiff.contDiffAt
  jet := HasFDerivAt.comp _ (by rw [map_zero]; exact CyclicCoordinates.play_deriv) L.hasFDerivAt

lemma Dot.su_gl {g L} (d : Dot special g L) : Dot general g L :=
  ⟨d.ok.mono fun _ h => special_det h,d.base,d.smooth,d.jet⟩

end Dot

open SurfaceMetric
variable [Digit] {A : Arena} {t : Therm}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {x : ComplexState A t Bool} {C : ℝ}

lemma SUCap.tilt (hx : SUCap x C) :
    Tilt (𝓝[special] 1) (sway x) (fun g => ‖g - 1‖) C := by
  intro B hB
  rw [eventually_nhdsWithin_iff]
  simpa using! hx.2 _ (sub_pos.mpr hB)

lemma SUCap.of_orbit (hx : OrbitBound x C) : SUCap x C :=
  ⟨hx.1, fun ε hε => (hx.2 ε hε).mono fun _ h _ => h⟩

lemma SUCap.mono (hx : SUCap x C) {D} (le : C ≤ D) : SUCap x D :=
  ⟨hx.1.trans le, fun ε hε => (hx.2 ε hε).mono fun _ h hg => (h hg).trans (by gcongr)⟩

lemma SULip.of_orbit (hx : OrbitLip x) : SULip x :=
  hx.imp fun _ => SUCap.of_orbit

lemma edge_arc {a b : ComplexState A t Unit} (h : Edge a b) : Arc a b :=
  ⟨h.1, h.2.1, SULip.of_orbit h.2.2⟩

section Rates
omit [Digit]
lemma tilt_rate {f : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun t => f t / |t|) (𝓝[≠] 0) (𝓝 c)) :
    Tilt (𝓝[≠] 0) f abs c := by
  intro d hd
  filter_upwards [h.eventually (gt_mem_nhds hd), self_mem_nhdsWithin]
    with t ht ne using ((div_lt_iff₀ (abs_pos.mpr ne)).mp ht).le

lemma rate_le_of_tilt {f : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun t => f t / |t|) (𝓝[≠] 0) (𝓝 c))
    (b : Tilt (𝓝[≠] 0) f abs C) : c ≤ C := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  refine le_of_tendsto h ?_
  filter_upwards [b d hd, self_mem_nhdsWithin] with t ht ne
  exact (div_le_iff₀ (abs_pos.mpr ne)).mpr ht

lemma tilt_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v} (h : HasDerivAt f v 0) :
    Tilt (𝓝[≠] 0) (fun t => ‖f t - f 0‖) abs ‖v‖ := by
  apply tilt_rate
  simpa [slope_def_module, norm_smul, div_eq_inv_mul] using! h.tendsto_slope.norm

end Rates

local notation "F" => Matrix ι ι ℂ

lemma SUCap.tilt_path (hx : SUCap x C) {g : ℝ → Two} {v}
    (h0 : g 0 = 1) (hd : HasDerivAt g v 0) (hg : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ special) :
    Tilt (𝓝[≠] 0) (sway x ∘ g) abs (C * ‖v‖) := by
  refine (hx.tilt.comp (tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_nhdsWithin_iff.mpr ⟨?_,hg⟩))).trans ?_ hx.1
  · rw [← h0]; exact hd.continuousAt
  · simpa [h0] using! tilt_deriv hd

lemma orbit_tilt_path {x : ComplexState A t ι} (hx : OrbitBound x C) {g : ℝ → F} {v}
    (h0 : g 0 = 1) (hd : HasDerivAt g v 0) :
    Tilt (𝓝[≠] 0) (sway x ∘ g) abs (C * ‖v‖) := by
  have t : Tendsto g (𝓝[≠] 0) (𝓝 1) := h0 ▸ hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ((orbit_tilt hx).comp t).trans (by simpa [h0] using! tilt_deriv hd) hx.1

variable [A.FlagInterpolation] [A.Fold] [StateSpace.WireLaw]

lemma thrust_of_tilt {x : ComplexState A t ι} {g : ℝ → F} {v}
    (h0 : g 0 = 1) (hd : HasDerivAt g v 0)
    (h : Tilt (𝓝[≠] 0) (sway x ∘ g) abs C) :
    OrbitDisplacementBound x v C := by
  intro s
  apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi C)
    (tendsto_id.const_mul |s|))
  filter_upwards [self_mem_nhdsWithin] with D hD
  refine thrust_of_path hd h0 ?_ s
  rw [← nhdsNE_sup_pure]
  refine eventually_sup.mpr ⟨?_, by simp [h0, sway_one]⟩
  simpa only [mul_comm D] using! h D hD

lemma Infinitesimal.thrust {x : ComplexState A t ι} {S} (h : Infinitesimal S x C)
    (v : F) (hv : ∀ s : ℝ, exp (s • v) ∈ S) :
    OrbitDisplacementBound x v (C * ‖v‖) := by
  have d := MExp.deriv_zero ℝ v
  obtain ⟨c, le, t⟩ := h.2 _ _ (by simp) d (.of_forall hv)
  exact (thrust_of_tilt (by simp) d (tilt_rate t)).mono le

lemma suCap_thrust_iff :
    SUCap x C ↔ 0 ≤ C ∧ ∀ v, OrbitDisplacementBound x (CyclicCoordinates.lift v) (C * ‖CyclicCoordinates.lift v‖) := by
  constructor
  · intro h
    refine ⟨h.1, fun v => ?_⟩
    have d := MExp.deriv_zero ℝ (CyclicCoordinates.lift v)
    exact thrust_of_tilt (by simp) d
      (h.tilt_path (by simp) d (.of_forall (CyclicCoordinates.exp_valid' v)))
  · rintro ⟨pos,h⟩
    refine ⟨pos, fun ε hp => CyclicCoordinates.beat ?_⟩
    have a : Tilt (𝓝 0) (fun v => sway x (exp (CyclicCoordinates.lift v)))
        (fun v => ‖CyclicCoordinates.lift v‖) C :=
      .of_le (.of_forall fun v => by simpa using h v 1) (fun _ => norm_nonneg _)
    have b : Tilt (𝓝 (0 : Two)) (‖·‖) (fun v => ‖exp v - 1‖) 1 := by
      have t : Asymptotics.IsEquivalent (𝓝 (0 : Two)) (fun v => exp v - 1) id := by
        unfold Asymptotics.IsEquivalent
        simpa using! (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Two)).isLittleO
      intro K hK
      have u := t.symm
      unfold Asymptotics.IsEquivalent at u
      filter_upwards [u.bound (sub_pos.mpr hK)] with v hv
      rw [sub_mul,one_mul] at hv
      exact (sub_le_sub_iff_right _).mp ((norm_sub_norm_le ..).trans hv)
    have d : Tendsto CyclicCoordinates.lift (𝓝 0) (𝓝 0) := by
      simpa using! CyclicCoordinates.lift.continuous.tendsto 0
    exact a.trans (b.comp d) pos _ (by simpa)

lemma Infinitesimal.suCap (h : Infinitesimal special x C) : SUCap x C :=
  suCap_thrust_iff.mpr ⟨h.1, fun v => h.thrust _ (CyclicCoordinates.exp_valid' v)⟩

lemma Infinitesimal.orbit {x : ComplexState A t ι} (h : Infinitesimal general x C) :
    OrbitBound x C :=
  orbit_iff.mpr ⟨h.1, fun v => h.thrust v (fun _ => vet_exp _)⟩

lemma su_local :
    SULip x ↔ LocallyLipschitzOn special (fun g => x.wire g) := by
  constructor
  · rintro ⟨K,h⟩ z hz
    have ct : ContinuousAt (fun g : Two => g⁻¹) z :=
      continuousAt_matrix_inv z (by
        simpa [ContinuousAt, Ring.inverse_eq_inv'] using continuousAt_inv₀ (special_det hz))
    have t : Tendsto (fun p : Two × Two => p.1⁻¹ * p.2) (𝓝 (z,z)) (𝓝 1) := by
      rw [← Matrix.nonsing_inv_mul z (isUnit_iff_ne_zero.mpr (special_det hz))]
      exact (ct.tendsto.comp continuousAt_fst.tendsto).mul continuousAt_snd.tendsto
    have a := t.eventually (h.2 _ zero_lt_one)
    rw [nhds_prod_eq] at a
    obtain ⟨s,hs,hx⟩ := mem_prod_same_iff.mp a
    obtain ⟨R,hR⟩ := exists_gt ‖z⁻¹‖
    have ks := h.1
    have rp : 0 < R := lt_of_le_of_lt (norm_nonneg _) hR
    refine ⟨⟨(K+1)*R, by positivity⟩, (s ∩ {g | ‖g⁻¹‖ < R}) ∩ special, ?_,
      LipschitzOnWith.of_dist_le_mul ?_⟩
    · rw [Set.inter_comm]
      exact inter_mem_nhdsWithin _ (inter_mem hs (ct.norm.eventually (gt_mem_nhds hR)))
    rintro g ⟨⟨gs,gr⟩,hg⟩ k ⟨⟨ks',_⟩,hk⟩
    have d := special_det hg
    have m := special_mul (special_inv hg) hk
    change _ ≤ (K+1)*R * _
    rw [← sway_relative d (special_det m), mul_assoc]
    refine (hx (a := (g,k)) ⟨gs,ks'⟩ m).trans ?_
    have gr : ‖g⁻¹‖ ≤ R := le_of_lt gr
    gcongr
    rw [dist_comm, dist_eq_norm,
      ← Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr d), ← mul_sub]
    exact (norm_mul_le ..).trans (by gcongr)
  · intro h
    obtain ⟨K,s,hs,hl⟩ := h special_one
    refine ⟨K,K.coe_nonneg, fun ε hp => ?_⟩
    rw [← eventually_nhdsWithin_iff]
    filter_upwards [hs] with g hg
    have := hl.dist_le_mul _ hg _ (mem_of_mem_nhdsWithin special_one hs)
    rw [StateSpace.wire_one, dist_eq_norm] at this
    exact this.trans (by gcongr; linarith)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
