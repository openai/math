module

public import OAI.Yamabe.TorusCap.TraceInterface
public import OAI.Yamabe.TorusCap.BoundaryHolonomyData
public import OAI.Yamabe.Monopole.TorusCentralizers
import OAI.Yamabe.Monopole.TorusExp
import OAI.Yamabe.TorusCap.BoundaryHolonomyLoopIdentities
import OAI.Yamabe.Manifolds.Bundle.HorizontalFrames
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.TorusCap.LowModeAnalysis.Parallel
import OAI.Yamabe.TorusCap.TraceInterfaceMotion
import OAI.Yamabe.TorusCap.BoundaryGauge.Rigidity

/-!
The support and transmission conditions constrain the holonomy of flat tangential traces
with vanishing spinor.
-/

namespace OAI

public section

namespace Yamabe.TorusCap

open Yamabe Monopole Manifolds TangentialTrace Localization.Holonomy Filter
open scoped Topology Real

set_option maxSynthPendingDepth 8

open scoped Yamabe.NormedInstances

/-! ## Straight-loop holonomy -/

/-- Pullback along a curve: constant connection b plus an error parallel for b.
Compute transport directly (b and the initial error a needn't commute). -/
private theorem holonomy_twist {A : Connection Tor3 GaugeGroup} {γ : ℝ → Tor3} (hγ : Smooth 1 γ)
    {a b : GaugeAlgebra}
    (h : ∀ s : ℝ, A (γ s) (Manifolds.diff γ s 1) =
      b + Lie.Ad GaugeGroup (Lie.exp GaugeGroup (-s • b)) a) :
    holonomy A γ = Lie.exp GaugeGroup (-b) * Lie.exp GaugeGroup (-a) := by
  let g (s : ℝ) := Lie.exp GaugeGroup (s • a) * Lie.exp GaugeGroup (s • b)
  have he (v : GaugeAlgebra) : Smooth 1 (fun s : ℝ => Lie.exp GaugeGroup (s • v)) :=
    ((Lie.smooth_exp GaugeGroup).of_le le_top).comp (smooth_id.smul smooth_const)
  have hg : Smooth 1 g := (he a).gmul (he b)
  have hf : (1 : Bundle Tor3 GaugeGroup).Horizontal A γ g⁻¹ Set.univ := by
    refine (Bundle.one_parallel_iff uniqueDiffOnLeaves_univ).mpr ⟨hg.ginv.smoothOn, ?_⟩
    rw [inv_inv]
    intro s _
    apply ContinuousLinearMap.ext_ring
    change Lie.logDerivative g s 1 = A (γ s) (Manifolds.diff γ s 1)
    rw [Lie.logDerivative_mul_apply ((he a) s) ((he b) s),
      Lie.logDerivative_exp_smul_apply, Lie.logDerivative_exp_smul_apply, one_smul, one_smul,
      ← Lie.exp_neg, h, neg_smul, add_comm]
  have hf' := hf.mono uniqueDiffOnLeaves_univ hγ.smoothOn (Bundle.uniqueDiffOnLeaves_seg zero_ne_one) (Set.subset_univ _)
  unfold holonomy Bundle.parallelTransport
  rw [Bundle.parallelTransportAlong_of_horizontal Bundle.regularOn_one hf']
  rw [Lie.exp_neg, Lie.exp_neg]
  simp [g]

/-- Evaluate a tangential field's connection component on a vector. -/
private noncomputable def velocity (v : Fin 3 → ℤ) : TangentialFiber →L[ℝ] GaugeAlgebra :=
  ∑ i, Hexagonal.hex (fun j => (v j : ℝ)) i • TangentialFiber.connectionComponent i

private theorem velocity_center (v) (t) :
    velocity v (flatReference t) = (-2 * π * (v 0 : ℝ)) • TorusAngles.lie t := by
  simp [velocity, Fin.sum_univ_succ, Hexagonal.hex_apply, smul_smul]
  congr 1
  ring

private theorem velocity_act (v g w) :
    velocity v (TangentialFiber.uniformAct g w) = Lie.Ad GaugeGroup g (velocity v w) := by
  simp [velocity]

private theorem exp_neg_velocity_center (v) (t) (s : ℝ) :
    Lie.exp GaugeGroup (-s • velocity v (flatReference t)) =
      DiagonalTorus.gauge ((s * (v 0 : ℝ)) • t).diag := by
  rw [velocity_center, ← TorusAngles.exp_lie, map_smul, smul_smul, smul_smul]
  congr 2
  ring

/-- Read a parallel deviation along the loop via transport from its starting point. -/
private theorem parallel_yLoop {r} {d : TangentialTrace} (hd : Parallel r d) (v o s) :
    d (yLoop v o s) = TangentialFiber.uniformAct
      (Lie.exp GaugeGroup (-s • velocity v (flatReference r))) (d o) := by
  obtain ⟨x, rfl⟩ := torusQuotient_surjective o
  have h (x) : d (torusQuotient x) = TangentialFiber.uniformAct (DiagonalTorus.gauge ((x 0 • r : TorusAngles).diag)) (d 0) :=
    parallel_transport hd x
  rw [yLoop, add_comm (torusQuotient x), ← torusQuotient_add, h, h, exp_neg_velocity_center]
  simp [add_smul, TorusAngles.diag_add]
  rfl

/-- One straight-loop holonomy kills one component of the error, using
parallelism in an appropriate background. The result at basepoint 0
does not require the loop to start at 0. -/
private theorem velocity_crit (v) :
    ∃ δ > (0 : ℝ), ∀ (r t : TorusAngles) (u : TangentialTrace) (o : Tor3),
      Parallel r (u - referenceTrace t : TangentialTrace) →
      (v 0 = 0 ∨ t = r) →
      (∀ y, ‖u y - referenceTrace t y‖ ≤ δ) →
      sliceHolonomy u v o = DiagonalTorus.gauge (((v 0 : ℝ) • t).diag) →
      velocity v ((u - referenceTrace t : TangentialTrace) 0) = 0 := by
  let S := {x : GaugeAlgebra | Lie.log GaugeGroup (Lie.exp GaugeGroup x) = x}
  have hS : S ∈ 𝓝 (0 : GaugeAlgebra) := Lie.log_exp_ee GaugeGroup
  have hinj : S.InjOn (Lie.exp GaugeGroup) := Set.LeftInvOn.injOn (f₁' := Lie.log GaugeGroup) (fun _ hx => hx)
  have hn : Tendsto (fun w => -velocity v w) (𝓝 0) (𝓝 0) := by
    simpa using! ((velocity v).continuous.neg.tendsto 0)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hn hS)
  refine ⟨δ, hδ, ?_⟩
  intro r t u o hd hrt hu hhol
  let d := u - referenceTrace t
  let a := velocity v (d o)
  let b := velocity v (flatReference t)
  -- By hrt, r and t give the same b along this loop. Thus the r-parallel
  -- deviation really is transported by the t-reference along the loop.
  have br : velocity v (flatReference r) = b := by
    rcases hrt with h | h <;> simp [b, velocity_center, h]

  have htw : sliceHolonomy u v o = Lie.exp GaugeGroup (-b) * Lie.exp GaugeGroup (-a) := by
    apply holonomy_twist (smooth_yLoop _ _)
    intro s
    rw [diff_yLoop, one_smul, sliceConnection_apply]
    have he (y) : u y = flatReference t + d y := by simp [d]
    simpa [velocity] using show velocity v (u (yLoop v o s)) =
      b + Lie.Ad GaugeGroup (Lie.exp GaugeGroup (-s • b)) a from by
        rw [he, map_add, parallel_yLoop hd, br, velocity_act]
  have hb : Lie.exp GaugeGroup (-b) = DiagonalTorus.gauge (((v 0 : ℝ) • t).diag) := by
    simpa [b] using exp_neg_velocity_center v t 1
  -- Cancel only the reference holonomy; use local injectivity
  -- of exp only on the error.
  have ha : -a = 0 := by
    have ho : d o ∈ Metric.closedBall 0 δ := by simpa [d] using hu o
    refine hinj (hsmall ho) (mem_of_mem_nhds hS) ?_
    rw [Lie.exp_zero]
    apply mul_left_cancel (a := Lie.exp GaugeGroup (-b))
    rw [← htw, hhol, mul_one, hb]
  have ha' : velocity v (d o) = 0 := neg_eq_zero.mp ha
  -- Transfer the vanishing to 0, where soft coordinates are read.
  obtain ⟨g, hg⟩ := parallel_transport_exists r o
  rw [hg _ hd, velocity_act] at ha'
  exact (Lie.Ad GaugeGroup g).injective (ha'.trans (map_zero _).symm)

/-! ## Rigidity -/

/-- Short-loop holonomies kill z. -/
private theorem z_crit :
    ∃ δ > (0 : ℝ), ∀ (r t : TorusAngles) (u : TangentialTrace),
      Parallel r (u - referenceTrace t : TangentialTrace) →
      (∀ y, ‖u y - referenceTrace t y‖ ≤ δ) →
      Sampled 0 u →
      transverseProjection r (u - referenceTrace t) = 0 := by
  obtain ⟨a, ha, h1⟩ := velocity_crit (Pi.single 1 1)
  obtain ⟨b, hb, h2⟩ := velocity_crit (Pi.single 2 1)
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro r t u hd hu hsamp
  obtain ⟨o, ho⟩ := hsamp
  have hshort (i : Fin 3) (hi : i ≠ 0) :
      sliceHolonomy u (Pi.single i 1) o = DiagonalTorus.gauge
      (((((Pi.single i 1 : Fin 3 → ℤ) 0) : ℝ) • t).diag) := by
    simpa [Ne.symm hi, TorusAngles.diag_zero] using (dist_le_zero.mp (ho i hi))
  have h₁ := h1 r t u o hd (.inl (by simp)) (fun y => (hu y).trans (min_le_left ..))
    (hshort _ (by decide))
  have h₂ := h2 r t u o hd (.inl (by simp)) (fun y => (hu y).trans (min_le_right ..))
    (hshort _ (by decide))
  simp [velocity, Hexagonal.hex_apply, Fin.sum_univ_succ] at h₁ h₂
  apply Subtype.ext
  rw [coe_transverseProjection, (projection_lowMode_eq_self_iff ..).mpr hd]
  simp [h₁, h₂]

private theorem eq_of_parallel {r t : TorusAngles} {u : TangentialTrace}
    (hd : Parallel r (u - referenceTrace t : TangentialTrace))
    (hf : Flat u)
    (hx : axialProjection r (u - referenceTrace t) = 0)
    (hz : transverseProjection r (u - referenceTrace t) = 0) :
    u = referenceTrace t := by
  have hw : spinorProjection r (u - referenceTrace t) = 0 := by
    apply Subtype.ext
    rw [coe_spinorProjection, (projection_lowMode_eq_self_iff ..).mpr hd]
    simp [hf.1]
  obtain ⟨hp, hn, hl⟩ := (parallel_iff ..).mp hd
  apply sub_eq_zero.mp
  apply ext_split r <;> simp [hp, hn, hl, hx, hz, hw]

private theorem supported_rigid_local (r : TorusAngles) :
    ∃ δ > (0 : ℝ), ∀ᶠ t in 𝓝 r, ∀ u : TangentialTrace,
      Supported t u → Flat u → (∀ y, ‖u y - referenceTrace t y‖ ≤ δ) →
      Sampled 0 u → u = referenceTrace t := by
  obtain ⟨a, ha, hz⟩ := z_crit
  obtain ⟨b, hb, hpar⟩ := parallel_of_flat_small r
  refine ⟨min a b, lt_min ha hb, ?_⟩
  filter_upwards [hpar, eventually_support_lowMode r] with t hp hs u hu hf hsm hsamp
  have hd := hp u hf ((coulomb_iff ..).mpr hu.l_zero)
    (fun y => (hsm y).trans (min_le_right ..))
  -- Support at t kills x even measured in r-coordinates.
  have hx := (hs _ hu).x_zero
  rw [(projection_lowMode_eq_self_iff ..).mpr hd, add_sub_cancel_left] at hx
  exact eq_of_parallel hd hf hx
    (hz r t u hd (fun y => (hsm y).trans (min_le_left ..)) hsamp)

/-- Rigidity under support, uniform on compact sets of centers.
Smallness is pointwise. `Sampled 0` asks for trivial holonomies along
the two short loops at some basepoint. -/
theorem supported_rigid (K : Set TorusAngles) (hK : IsCompact K) :
    ∃ δ > (0 : ℝ), ∀ t ∈ K, ∀ u : TangentialTrace,
      Supported t u → Flat u → (∀ y, ‖u y - referenceTrace t y‖ ≤ δ) →
      Sampled 0 u → u = referenceTrace t := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp⟩
  · rintro s t hst ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun r hr => h r (hst hr)⟩
  · rintro s t ⟨a, ha, hs⟩ ⟨b, hb, ht⟩
    refine ⟨min a b, lt_min ha hb, ?_⟩
    rintro r (hr | hr) u hu hf hsm
    · exact hs r hr u hu hf fun y => (hsm y).trans (min_le_left ..)
    · exact ht r hr u hu hf fun y => (hsm y).trans (min_le_right ..)
  · intro r _
    obtain ⟨δ, hδ, h⟩ := supported_rigid_local r
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, δ, hδ, fun _ ht => ht⟩

/-- Meridian sees x once z vanishes, since axial winding is nonzero. -/
private theorem x_crit {p j : ℤ} (hp : p ≠ 0) {t} {d : TangentialTrace}
    (hd : Parallel t d) (hz : transverseProjection t d = 0)
    (hv : velocity ![p, -1, j] (d 0) = 0) :
    axialProjection t d = 0 := by
  have hs := (projection_lowMode_eq_self_iff ..).mpr hd
  have h₁ := congrArg (fun z : LowModes.transverseSpace t => ComplexAdjoint.re z) hz
  have h₂ := congrArg (fun z : LowModes.transverseSpace t => ComplexAdjoint.im z) hz
  simp [coe_transverseProjection, hs] at h₁ h₂
  apply Subtype.ext
  rw [coe_axialProjection, hs]
  simpa [velocity, Fin.sum_univ_succ, Hexagonal.hex_apply, h₁, h₂, hp] using hv

/-- Rigidity under transmission at a fixed center.
Use short-loop holonomies on exterior; on cap, use meridian holonomy
(matching the reference by `ht`). -/
theorem transmission_rigid (t : TorusAngles) (p j : ℤ) (hp : p ≠ 0)
    (ht : (DiagonalTorus.gauge t.diag) ^ p = GaugeGroup.z) :
    ∃ δ > (0 : ℝ), ∀ h : ℝ, ∀ u v : TangentialTrace,
      Transmission t h u v → Flat u → Flat v →
      (∀ y, ‖u y - referenceTrace t y‖ ≤ δ) →
      (∀ y, ‖v y - referenceTrace t y‖ ≤ δ) →
      Sampled 0 u → MeridionalHolonomy p j v →
      u = referenceTrace t ∧ v = referenceTrace t := by
  obtain ⟨a, ha, hz⟩ := z_crit
  obtain ⟨b, hb, hpar⟩ := parallel_of_flat_small t
  obtain ⟨c, hc, hvel⟩ := velocity_crit ![p, -1, j]
  refine ⟨min (min a c) b, lt_min (lt_min ha hc) hb, ?_⟩
  intro h u v hu uf vf us vs hs hm
  have du := hpar.self_of_nhds u uf ((coulomb_iff ..).mpr hu.l_zero)
    (fun y => le_trans (us y) (min_le_right ..))
  have dv := hpar.self_of_nhds v vf ((coulomb_iff ..).mpr hu.cap_l_zero)
    (fun y => le_trans (vs y) (min_le_right ..))
  -- Short holonomies kill exterior z, hence cap z.
  -- Then meridian holonomy kills cap x, hence exterior x.
  have uz := hz t t u du
    (fun y => le_trans (us y) ((min_le_left ..).trans (min_le_left ..))) hs
  have vz : transverseProjection t (v - referenceTrace t) = 0 := by rw [hu.z, uz, smul_zero]
  have vx : axialProjection t (v - referenceTrace t) = 0 := by
    refine x_crit hp dv vz (hvel t t v 0 dv (.inr rfl)
      (fun y => le_trans (vs y) ((min_le_left ..).trans (min_le_right ..))) ?_)
    rw [Int.cast_smul_eq_zsmul]
    simp only [Matrix.cons_val_zero, TorusAngles.diag_zsmul, map_zpow, ht]
    exact hm
  have ux : axialProjection t (u - referenceTrace t) = 0 := by rw [hu.x, vx, smul_zero]
  exact ⟨eq_of_parallel du uf ux uz, eq_of_parallel dv vf vx vz⟩

end Yamabe.TorusCap

end

end OAI
