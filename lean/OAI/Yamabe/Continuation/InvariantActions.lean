module

public import OAI.Yamabe.Continuation.CircleQuotient
public import OAI.Yamabe.Continuation.Involution
public import OAI.Yamabe.Gauge.AffineAction
import OAI.Yamabe.Gauge.ActionDifferential
import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups

namespace OAI

/-!
# Restriction of actions

Descend an action on fixed configurations to the quotient group.
Pass along the hypotheses on the action needed for Fredholm theory.
-/

public section
noncomputable section

namespace Yamabe.Continuation.PerturbedEquations.CentralQuotient
open Yamabe Manifolds Gauge Filter Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {K G : Type}
  [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {c : K →G G}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : E →L[ℝ] E}

structure LiftedRepresentation (d : CircleQuotient c) (ρ : SmoothRepresentation G E)
    (ρ' : SmoothRepresentation d.H (Fixed u)) : Prop where
  invol : Function.Involutive u
  lin (g : G) (x : Fixed u) : (ρ'.lin (d.q g) x : E) = ρ.lin g x

structure LiftedAction (d : CircleQuotient c) (a : AffineAction G E)
    (a' : AffineAction d.H (Fixed u)) : Prop
    extends LiftedRepresentation d a.toSmoothRepresentation a'.toSmoothRepresentation where
  act (g : G) (x : Fixed u) : (a'.act (d.q g) x : E) = a.act g x

/-! ## Construction -/

omit [LieGroup K] in
private theorem desc {X : Type} [TopologicalSpace X] [Space X]
    (d : CircleQuotient c) (f : G → X) (hf : Smooth ⊤ f)
    (h : ∀ g z, f (g * c z) = f g) :
    ∃ s : d.H → X, Smooth ⊤ s ∧ ∀ g, s (d.q g) = f g := by
  choose r hr using d.surjective
  have eq (g) : f (r (d.q g)) = f g := by
    obtain ⟨z, hz⟩ := (d.ker (g⁻¹ * r (d.q g))).mp (by rw [map_mul, hr, map_inv, inv_mul_cancel])
    simpa only [hz, mul_inv_cancel_left] using h g z
  refine ⟨f ∘ r, fun y => ?_, eq⟩
  obtain ⟨t, ht, et⟩ := d.lift y
  apply ((hf _).comp ht).congr_of_eventuallyEq
  filter_upwards [et] with z hz
  simpa only [Function.comp_apply, hz] using eq (t z)

private theorem rep_mk (f : G → E →L[ℝ] E) (hf : Smooth ⊤ f)
    (hone : ∀ x, f 1 x = x)
    (hmul : ∀ g g' x, f (g*g') x = f g (f g' x)) :
    ∃ ρ : SmoothRepresentation G E, ∀ g x, ρ.lin g x = f g x := by
  let e : G → E ≃L[ℝ] E := fun g =>
    .equivOfInverse (f g) (f g⁻¹)
      (fun x => by rw [← hmul, inv_mul_cancel, hone])
      (fun x => by rw [← hmul, mul_inv_cancel, hone])
  have smooth : Smooth ⊤ e :=
    (smooth_induced_iff isEmbedding_clePair.isInducing).mpr (hf.prodMk (hf.comp smooth_id.ginv))
  exact ⟨⟨{
    toFun := e
    map_one' := ContinuousLinearEquiv.ext (funext hone)
    map_mul' := fun g g' => ContinuousLinearEquiv.ext (funext (hmul g g'))
    smooth' := smooth
  }⟩, fun _ _ => rfl⟩

omit [LieGroup G] in
theorem involutive_lin (ρ : SmoothRepresentation G E) (j : G) (hj : j * j = 1) :
    Function.Involutive (ρ.lin j) := by
  intro x
  change (ρ.lin j * ρ.lin j) x = x
  rw [← map_mul, hj, map_one]
  rfl

omit [LieGroup K] in
theorem exists_repLift (d : CircleQuotient c) (ρ : SmoothRepresentation G E)
    (j : G) (hj : j * j = 1) (hc : ∀ g, j * g = g * j)
    (fix : ∀ x : Fixed (ρ.lin j : E →L[ℝ] E), ∀ z, ρ.lin (c z) x = x) :
    ∃ ρ' : SmoothRepresentation d.H (Fixed (ρ.lin j : E →L[ℝ] E)), LiftedRepresentation d ρ ρ' := by
  let u : E →L[ℝ] E := ρ.lin j
  have hu : Function.Involutive u := involutive_lin ρ j hj
  let C : (E →L[ℝ] E) → Fixed u →L[ℝ] Fixed u :=
    fun L => proj u ∘L L ∘L (Fixed u).subtypeL
  have sC : Smooth ⊤ C := smooth_iff.mpr (contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const))
  let F : G → Fixed u →L[ℝ] Fixed u := fun g => C (ρ.lin g)
  have descends (g z) : F (g * c z) = F g := by
    refine ContinuousLinearMap.ext fun x => ?_
    change proj u (ρ.lin (g * c z) x) = proj u (ρ.lin g x)
    rw [map_mul]
    exact congrArg (fun y => proj u (ρ.lin g y)) (fix x z)
  obtain ⟨f, hf, ef⟩ := desc d F (sC.comp ρ.smooth_lin) descends
  have eq (g) (x : Fixed u) : (f (d.q g) x : E) = ρ.lin g x := by
    rw [ef]
    apply coe_proj_of_fix hu
    change (ρ.lin j * ρ.lin g) x = ρ.lin g x
    rw [← map_mul, hc, map_mul]
    exact congrArg (ρ.lin g) x.2
  have hone (x) : f 1 x = x := by
    apply Subtype.ext
    rw [← map_one d.q, eq, map_one]
    rfl
  have mul (y y' x) : f (y*y') x = f y (f y' x) := by
    obtain ⟨g, rfl⟩ := d.surjective y
    obtain ⟨g', rfl⟩ := d.surjective y'
    apply Subtype.ext
    rw [← map_mul, eq, eq, eq, map_mul]
    rfl
  obtain ⟨ρ', hr⟩ := rep_mk f hf hone mul
  exact ⟨ρ', hu, fun g x => (congrArg Subtype.val (hr _ _)).trans (eq g x)⟩

omit [LieGroup K] in
theorem exists_actLift (d : CircleQuotient c) (a : AffineAction G E)
    (j : G) (hj : j * j = 1) (hc : ∀ g, j * g = g * j) (hj' : a.shift j = 0)
    (shift_eq_zero : ∀ z, a.shift (c z) = 0)
    (fix : ∀ x : Fixed (a.lin j : E →L[ℝ] E), ∀ z, a.lin (c z) x = x) :
    ∃ a' : AffineAction d.H (Fixed (a.lin j : E →L[ℝ] E)), LiftedAction d a a' := by
  obtain ⟨ρ, hr⟩ := exists_repLift d a.toSmoothRepresentation j hj hc fix
  let u : E →L[ℝ] E := a.lin j
  have hp : Smooth ⊤ (proj u) := smooth_iff.mpr (proj u).contDiff
  obtain ⟨s, hs, es⟩ := desc d (fun g => proj u (a.shift g)) (hp.comp a.smooth_shift) (fun g z => by
    rw [a.shift_mul, shift_eq_zero, map_zero, zero_add])
  have eq (g) : (s (d.q g) : E) = a.shift g := by
    rw [es]
    apply coe_proj_of_fix hr.invol
    have h := congrArg a.shift (hc g)
    rwa [a.shift_mul, a.shift_mul, hj', add_zero, map_zero, zero_add] at h
  have mul (y y') : s (y*y') = ρ.lin y (s y') + s y := by
    obtain ⟨g, rfl⟩ := d.surjective y
    obtain ⟨g', rfl⟩ := d.surjective y'
    apply Subtype.ext
    rw [← map_mul, eq, Submodule.coe_add, hr.lin, eq, eq, a.shift_mul]
  refine ⟨⟨ρ, s, hs, mul⟩, hr, fun g x => ?_⟩
  change ((ρ.lin (d.q g) x : E) + (s (d.q g) : E)) = _
  rw [hr.lin, eq]
  rfl

/-! ## CompactDerivative actions -/

variable {d : CircleQuotient c} {ρ : SmoothRepresentation G E} {ρ' : SmoothRepresentation d.H (Fixed u)}
  {a : AffineAction G E} {a' : AffineAction d.H (Fixed u)}

omit [LieGroup K] in
/-- Velocity and infinitesimal rotation pass to the fixed subspace
by differentiating the orbit. -/
private theorem diffs {L : Lie G →L[ℝ] E} {L' : Lie d.H →L[ℝ] Fixed u}
    {f : G → E} {f' : d.H → Fixed u}
    (hf : HasFDerivAt (fun x => f (Lie.exp G x)) L 0)
    (hf' : HasFDerivAt (fun x => f' (Lie.exp d.H x)) L' 0)
    (eq : ∀ g, (f' (d.q g) : E) = f g) (ξ) :
    (L' ξ : E) = L (d.ι ξ) := by
  have h : (Fixed u).subtypeL ∘L L' = L ∘L d.ι := by
    apply ((Fixed u).subtypeL.hasFDerivAt.comp 0 hf').unique
    rw [← map_zero d.ι] at hf
    refine (hf.comp 0 d.ι.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    rw [Function.comp_apply, Function.comp_apply, ← d.exp]
    exact eq _
  exact congrArg (· ξ) h

omit [LieGroup K] in
theorem LiftedRepresentation.compact_derivative (h : LiftedRepresentation d ρ ρ')
    (hg : ρ.CompactDerivative) : ρ'.CompactDerivative := by
  intro x
  have eq : ρ'.d x = proj u ∘L ρ.d x ∘L d.ι := ContinuousLinearMap.ext fun ξ => by
    have eq' : (ρ'.d x ξ : E) = ρ.d x (d.ι ξ) :=
      diffs (f := fun g => ρ.lin g x) (f' := fun k => ρ'.lin k x)
        (ρ.hasFDerivAt_d x) (ρ'.hasFDerivAt_d x) (fun g => h.lin g x) ξ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← eq', proj_coe h.invol]
  rw [eq]
  exact ((hg x).comp_clm d.ι).clm_comp (proj u)

namespace LiftedAction

variable (h : LiftedAction d a a')

include h

omit [LieGroup K] in
theorem vel (x : Fixed u) (ξ) :
    (a'.velocity x ξ : E) = a.velocity x (d.ι ξ) :=
  diffs (f := fun g => a.act g x) (f' := fun k => a'.act k x)
    (a.hasFDerivAt_velocity x) (a'.hasFDerivAt_velocity x) (fun g => h.act g x) ξ

omit [LieGroup K] in
theorem vel_fixed (x : Fixed u) (ξ) :
    u (a.velocity x ξ) = a.velocity x ξ := by
  have eq : u ∘L a.velocity x = a.velocity x := by
    apply (u.hasFDerivAt.comp 0 (a.hasFDerivAt_velocity x)).unique
    refine (a.hasFDerivAt_velocity x).congr_of_eventuallyEq (Eventually.of_forall fun ξ => ?_)
    rw [Function.comp_apply, ← h.act]
    exact (fixed_coe u _).trans (h.act _ _)
  exact congrArg (· ξ) eq

omit [LieGroup K] in
theorem proper (hg : a.SequentiallyProper) : a'.SequentiallyProper := by
  intro g x y z hx hz
  choose f ef using fun n => d.surjective (g n)
  have hx' : Tendsto (fun n => (x n : E)) atTop (𝓝 (y : E)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hx
  have hz' : Tendsto (fun n => a.act (f n) (x n)) atTop (𝓝 (z : E)) := by
    refine (continuous_subtype_val.continuousAt.tendsto.comp hz).congr
      (fun n => ?_)
    rw [Function.comp_apply, ← h.act, ef]
  obtain ⟨φ, k, hφ, hk⟩ := hg hx' hz'
  exact ⟨φ, d.q k, hφ, (d.q.smooth.continuous.continuousAt.tendsto.comp hk).congr
    (fun n => ef (φ n))⟩

omit [LieGroup K] in
theorem slope (hg : a.BoundedSlope) : a'.BoundedSlope := by
  intro R
  obtain ⟨C, hC⟩ := hg R
  refine ⟨C, fun y x hx hx' => ?_⟩
  obtain ⟨g, rfl⟩ := d.surjective y
  refine le_trans ?_ (hC g x hx (by rw [← h.act]; exact hx'))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => ?_)
  change ‖(a'.lin (d.q g) v : E)‖ ≤ _
  rw [h.lin]
  exact (a.lin g : E →L[ℝ] E).le_opNorm v

omit h in
theorem bumps (hg : HasBumps E) : HasBumps (Fixed u) := by
  intro s hs
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨f, hf, hf1, hf2⟩ := hg t ht
  refine ⟨_, hf.comp (smooth_iff.mpr (Fixed u).subtypeL.contDiff),
    hf1.comp_tendsto (continuous_subtype_val.tendsto (0 : Fixed u)), ?_⟩
  intro x hx
  exact hts (hf2 (continuous_subtype_val.closure_preimage_subset (Function.support f) hx))

omit [LieGroup K] in
theorem regular_action (hg : a.Regular) : a'.Regular where
  compact_derivative := h.toLiftedRepresentation.compact_derivative hg.compact_derivative
  proper := h.proper hg.proper
  bounded_slope := h.slope hg.bounded_slope
  split := by
    obtain ⟨B, hB⟩ := hg.split
    refine ⟨d.π ∘L B ∘L (Fixed u).subtypeL, ?_⟩
    suffices eq :
        (d.π ∘L B ∘L (Fixed u).subtypeL) ∘L a'.velocity 0 - .id ℝ _ =
          d.π ∘L (B ∘L a.velocity 0 - .id ℝ _) ∘L d.ι by
      rw [eq]
      exact (hB.comp_clm d.ι).clm_comp d.π
    refine ContinuousLinearMap.ext fun ξ => ?_
    change d.π (B (a'.velocity 0 ξ)) - ξ = d.π (B (a.velocity 0 (d.ι ξ)) - d.ι ξ)
    rw [h.vel, map_sub, d.split]
    rfl
  has_bumps := bumps hg.has_bumps

/-! ## Orbit spaces -/

omit [LieGroup K] in
theorem free (x : Fixed u)
    (hx : ∀ g, a.act g x = x → g ∈ Set.range c) : a'.Free x := by
  intro y hy
  obtain ⟨g, rfl⟩ := d.surjective y
  exact (d.ker _).mpr (hx _ (by rw [← h.act, hy]))

omit [LieGroup K] in
theorem stable {s : Set E} (hs : a.Stable s) :
    a'.Stable (Subtype.val ⁻¹' s) := by
  intro y x hx
  obtain ⟨g, rfl⟩ := d.surjective y
  rw [Set.mem_preimage, h.act]
  exact hs g hx

omit [LieGroup K] in
theorem orbit_eq (x y : Fixed u) :
    a'.orbitProjection x = a'.orbitProjection y ↔ a.orbitProjection x = a.orbitProjection y := by
  rw [a'.q_eq_q, a.q_eq_q]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨g, rfl⟩ := d.surjective k
    exact ⟨g, (h.act _ _).symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, Subtype.ext ((h.act _ _).trans hg)⟩

omit [LieGroup K] in
theorem embedding : ∃ F : a'.OrbitSpace → a.OrbitSpace, IsEmbedding F ∧
    ∀ x, F (a'.orbitProjection x) = a.orbitProjection x := by
  choose s hs using a'.surjective_q
  let F : a'.OrbitSpace → a.OrbitSpace := fun q => a.orbitProjection (s q)
  have eq (x) : F (a'.orbitProjection x) = a.orbitProjection x := (h.orbit_eq _ _).mp (hs _)
  suffices IsClosedEmbedding F from ⟨F, this.isEmbedding, eq⟩
  rw [IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
  refine ⟨?_, fun _ _ he => (hs _).symm.trans (((h.orbit_eq _ _).mpr he).trans (hs _)), ?_⟩
  · apply (a'.isOpenMap_q.isQuotientMap a'.continuous_q a'.surjective_q).continuous_iff.mpr
    rw [show F ∘ a'.orbitProjection = a.orbitProjection ∘ Subtype.val from funext eq]
    exact a.continuous_q.comp continuous_subtype_val
  · intro v hv
    have pre : a.orbitProjection ⁻¹' (F '' v) = Subtype.val '' (a'.orbitProjection ⁻¹' v) := by
      ext x
      constructor
      · rintro ⟨y, hy, hfy⟩
        obtain ⟨g, rfl⟩ := a.q_eq_q.mp (show a.orbitProjection (s y) = a.orbitProjection x from hfy)
        exact ⟨a'.act (d.q g) (s y), by rw [Set.mem_preimage, a'.q_act, hs]; exact hy,
          h.act _ _⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, hx, eq _⟩
    apply (a.isOpenMap_q.isQuotientMap a.continuous_q a.surjective_q).isClosed_preimage.mp
    rw [pre]
    have hc : IsClosed (Fixed u : Set E) := inferInstance
    exact hc.isClosedEmbedding_subtypeVal.isClosedMap _ (hv.preimage a'.continuous_q)

end LiftedAction
end Yamabe.Continuation.PerturbedEquations.CentralQuotient

end

end

end OAI
