module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspKernels
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.FiniteArea
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveDisks
import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Domain
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.FiniteMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PlaneMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes

/-!
# Modular curve presentation and geometry of cores

Using notably MCurve's modular-curve/disks API and the Rankin fundamental
domain, including to deduce finite area and hence a capping (by the general theory).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Set Filter Topology CongruenceSubgroup
open scoped MatrixGroups UpperHalfPlane

namespace Ballast

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped OAI.NumberTheory.Transcendence.MixedTate.Rankin

variable {S : Type} [TopologicalSpace S]

lemma deck_iso {G X : Type} [Group G] [TopologicalSpace X] [ConnectedSpace X] [MulAction G X]
    {p : X → S} (hp : IsQuotientCoveringMap p G) :
    Reg p ∧ ∃ e : G ≃* deck p, ∀ g x, (e g).val x = g • x := by
  have := hp.toContinuousConstSMul
  have := hp.isCancelSMul
  let d (g : G) : deck p := ⟨Homeomorph.smul g, fun _ => hp.map_smul g⟩
  have h : Reg p := ⟨inferInstance, hp.surjective, hp.isCoveringMap _ _, fun _ _ eq =>
    (hp.apply_eq_iff_mem_orbit.mp eq.symm).imp' d (fun _ => id)⟩
  let x : X := Classical.ofNonempty
  let φ : G →* deck p :=
    ⟨⟨d, h.deck_ext (one_smul G x)⟩, fun a b => h.deck_ext (mul_smul a b x)⟩
  refine ⟨h, MulEquiv.ofBijective φ ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · exact fun g g' eq => IsCancelSMul.right_cancel g g' x (congr(($eq).val x))
  · intro a
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (deck_act a x)
    exact ⟨g, h.deck_ext hg⟩

lemma cancel {N : ℕ} (h : 3 ≤ N) : IsCancelSMul Γ(N) ℍ :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g _ e =>
    Subtype.ext ((IsNeat.gamma h le_rfl).free g.property e)

public theorem of_prerequisites : Ballast where
  model {S} _ _ _ {p N} h hp surj fiber := by
    have := cancel h
    have op : IsOpenMap p := by
      refine isOpenMap_iff_nhds_le.mpr fun z =>
        ((HolAt.constant_or_open (hp z)).resolve_left ?_).ge
      -- Same argument as SurfaceMetric.FiniteSurfaceMaps, FiniteHol.of_nonconstant
      intro e
      have := SurfaceEnergy.MeromorphicJets.punct (p z)
      obtain ⟨y, ne⟩ := (show ∀ᶠ y in 𝓝[≠] (p z), y ≠ p z from self_mem_nhdsWithin).exists
      obtain ⟨w, rfl⟩ := surj y
      have k : Hol (fun _ : ℍ => p z) := contMDiff_const
      exact ne (((FiniteSurfaceMaps.continues hp k).apply_eq_of_preconnectedSpace z w).mp e).self_of_nhds
    have q : IsQuotientCoveringMap p Γ(N) :=
      (op.isQuotientMap hp.continuous surj).isQuotientCoveringMap_of_properlyDiscontinuousSMul
        (eq_comm.trans (fiber _ _))
    obtain ⟨r,e,act⟩ := deck_iso q
    refine ⟨⟨hp, r.cover, surj⟩, e.symm, fun g z => ?_⟩
    simpa only [MulEquiv.apply_symm_apply] using! act (e.symm g) z

open MeasureTheory

lemma plane_area {g : ConformalMetric ℍ} (hg : Fits (S := ℍ) .hyp id g) : g.area = volume := by
  obtain ⟨c, t, co⟩ : ∃ c : Tile ℍ, c.target = univ ∧ ⇑c.symm = UpperHalfPlane.coe :=
    QuotientMetricDescent.tile .hyp
  ext s hs
  have mt := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image' hs
  have sub : s ⊆ c.target := t ▸ subset_univ _
  have src : UpperHalfPlane.coe '' s ⊆ c.source := by
    rw [← co]
    exact image_subset_iff.mpr (fun _ h => c.map_target (sub h))
  have b : c '' (UpperHalfPlane.coe '' s) = s := by
    rw [← co]
    exact c.image_symm_image_of_subset_target sub
  refine (congrArg g.area b.symm).trans ?_
  rw [g.isArea c mt src, UpperHalfPlane.volume_eq_lintegral]
  refine setLIntegral_congr_fun mt ?_
  rintro _ ⟨z,hz,rfl⟩
  have e : g.stretch c z = Kind.hyp.factor (c z) :=
    QuotientMetricDescent.coord_stretch hg co (src ⟨_,hz,rfl⟩)
  dsimp only
  rw [e, show c (z : ℂ) = z by rw [← co]; exact c.right_inv (sub hz)]
  change ENNReal.ofReal (z.im⁻¹ ^ 2) = _
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp [abs_of_pos z.im_pos]

public theorem reef [Keel] [Hull] [CuspAreaBounds] : Nonempty LevelThreeModel := by
  have := cancel (N := 3) le_rfl
  let Y := Quotient (MulAction.orbitRel Γ(3) ℍ)
  let p : ℍ → Y := Quotient.mk _
  have hp : IsQuotientCoveringMap p Γ(3) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  obtain ⟨r,e,act⟩ := deck_iso hp
  obtain ⟨charts,surf,h⟩ := Hull.quotient_surface r (by
    rintro d
    obtain ⟨a,rfl⟩ := e.surjective d
    rw [funext (act a)]
    exact Axis.smul_hol (a.val : SL(2, ℝ)))
  have model : Model .hyp p := ⟨h, r.cover, r.surj⟩
  obtain ⟨g,hg⟩ := Keel.gown model
  borelize Y
  have fin : IsFiniteMeasure g.area := by
    obtain ⟨D⟩ := OAI.NumberTheory.Transcendence.MixedTate.Rankin.exists_domain Γ(3)
      (fun _ m _ => (IsNeat.gamma le_rfl le_rfl).free m)
    have inj : InjOn p D.carrier := by
      intro z hz w hw eq
      obtain ⟨a,rfl⟩ := hp.apply_eq_iff_mem_orbit.mp eq
      have v : a = 1 := (D.unique w).unique hz (show (1 : Γ(3)) • w ∈ D.carrier by rwa [one_smul])
      simp only [v, one_smul]
    have im : p '' D.carrier = univ := eq_univ_of_forall fun y => by
      obtain ⟨z,rfl⟩ := r.surj y
      obtain ⟨a,ha⟩ := (D.unique z).exists
      exact ⟨_,ha,hp.map_smul a⟩
    obtain ⟨k,hk⟩ : ∃ k : ConformalMetric ℍ, Fits (S := ℍ) .hyp id k := Keel.plane_gown .hyp
    constructor
    have pull : k.Pull g p := Keel.pull hg hk
    rw [← im, pull.area_image h r.cover.isLocalHomeomorph D.measurableSet inj, plane_area hk]
    exact D.finite
  exact ⟨⟨Y,p,(CuspAreaBounds.cusp model hg).1,e,act,g,hg⟩⟩

end Ballast

namespace DoubleLeakage

/-! ## Kernel subgroups -/

variable (R : LevelThreeModel) (r : Roof R.p)

@[expose] public def anchor : Subgroup SL(2, ℤ) :=
  (R.kernel r).map Γ(3).subtype

public theorem sub : anchor R r ≤ Γ(3) := by
  rintro _ ⟨γ,-,rfl⟩; exact γ.property

lemma kernel : R.kernel r = (r.ψ.comp R.gamma.toMonoidHom).ker := rfl

lemma index : (R.kernel r).index = Nat.card (deck r.b) := by
  rw [kernel]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
    (r.ψ.comp R.gamma.toMonoidHom)
    (r.ψ_surj.comp R.gamma.surjective)).toEquiv

public theorem extent : (R.kernel r).Normal ∧ (R.kernel r).FiniteIndex :=
  ⟨by rw [kernel]; infer_instance, ⟨by rw [index]; exact Nat.card_pos.ne'⟩⟩

public theorem count : (anchor R r).index = Γ(3).index * Nat.card (deck r.b) := by
  rw [anchor, Subgroup.index_map_subtype, index, mul_comm]

public instance : (anchor R r).FiniteIndex :=
  ⟨by rw [count]; exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero) Nat.card_pos.ne'⟩

variable [Hull]

lemma reg : Reg R.p := Hull.model_reg R.fleet.toModel

public theorem ground : Ground R := by
  have c : Reg (id : R.Y → _) := by
    -- as Plate.asRoof, KeelSchwarz.plane_ready
    refine ⟨inferInstance, Function.surjective_id, ?_, fun _ _ h => ⟨1,h⟩⟩
    have h : IsClosedMap (id : R.Y → _) := (Homeomorph.refl R.Y).isClosedMap
    exact isCoveringMap_iff_isCoveringMapOn_univ.mpr
      (h.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => finite_singleton x)
        (Homeomorph.refl R.Y).isLocalHomeomorph.isLocalHomeomorphOn)
  exact ⟨reg R, c, Hull.deck_finite c (fun x => finite_singleton x), fun a =>
    ⟨1,c.deck_ext (deck_act a (R.p UpperHalfPlane.I)).symm⟩⟩

public theorem base (c : Cap R.Y) :
    let r := (ground R).roof c
    R.kernel r = ⊤ ∧ Nat.card (deck r.b) = 1 := by
  intro r
  have h : R.kernel r = ⊤ := top_unique (fun _ _ => rfl)
  exact ⟨h, by rw [← index, h, Subgroup.index_top]⟩

variable [Hoist]

public theorem kernel_iff (z w : ℍ) :
    r.q z = r.q w ↔ ∃ γ ∈ R.kernel r, γ.val • z = w := by
  rw [Hoist.q_iff (reg R), R.gamma.surjective.exists]
  simp_rw [R.gamma_apply]
  rfl

public theorem fiber (z w : ℍ) :
    r.q z = r.q w ↔ ∃ γ ∈ anchor R r, γ • z = w := by
  rw [kernel_iff]
  change _ ↔ ∃ γ ∈ Γ(3).subtype '' ↑(R.kernel r), _
  rw [exists_mem_image]
  rfl

public theorem exactKernel (A : Subgroup Γ(3)) [A.Normal] [A.FiniteIndex] :
    ∃ r : Roof R.p, R.kernel r = A := by
  obtain ⟨r,e⟩ := Hoist.kernel_roof (reg R) (show Hol R.p from R.fleet.hol) R.fleet.cap
    (A.comap R.gamma.symm.toMonoidHom) inferInstance ⟨by
      rw [Subgroup.index_comap_of_surjective _ (show Function.Surjective R.gamma.symm.toMonoidHom
        from R.gamma.symm.surjective)]
      exact Subgroup.FiniteIndex.index_ne_zero⟩
  refine ⟨r, ?_⟩
  ext γ
  rw [LevelThreeModel.kernel,e]
  change R.gamma.symm (R.gamma γ) ∈ A ↔ _
  rw [MulEquiv.symm_apply_apply]

public theorem intersection (A : Subgroup Γ(3)) [A.Normal] [A.FiniteIndex] (N : ℕ)
    (h : 0 < N) :
    ∃ r : Roof R.p, ∀ γ, γ ∈ R.kernel r ↔ γ ∈ A ∧ γ.val ∈ Γ(N) := by
  have : NeZero N := ⟨h.ne'⟩
  have := Gamma_normal N
  obtain ⟨r,e⟩ := exactKernel R (A ⊓ Γ(N).subgroupOf Γ(3))
  exact ⟨r, by rw [e]; intro; rfl⟩

public theorem deep (A : Subgroup Γ(3)) [A.FiniteIndex] (N : ℕ) (h : 0 < N) :
    ∃ r : Roof R.p, R.kernel r ≤ A ∧ R.Deep r N := by
  obtain ⟨r,e⟩ := intersection R A.normalCore N h
  exact ⟨r, fun _ m => A.normalCore_le ((e _).mp m).1, fun _ m => ((e _).mp m).2⟩

end DoubleLeakage

/-! ## Cores -/

namespace DoubleLeakage

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve ModularGroup
open scoped OAI.NumberTheory.Transcendence.MixedTate.Rankin

public theorem core_mono {H H' : ℝ} {τ : ℍ} (he : H ≤ H') (h : inCore H τ) :
    inCore H' τ := fun g => (h g).trans he

public theorem core_smul (H : ℝ) (γ : SL(2, ℤ)) (τ : ℍ) : inCore H (γ • τ) ↔ inCore H τ := by
  simp only [inCore, ← mul_smul]
  symm
  exact (Group.mulRight_bijective γ).2.forall

public theorem core_high {τ : ℍ} (h : 1 ≤ τ.im) (H : ℝ) : inCore H τ ↔ τ.im ≤ H :=
  ⟨fun k => one_smul (SL(2, ℤ)) τ ▸ k 1, fun k g => (im_le_max τ g).trans
    (max_le k (((one_div_le_one_div_of_le zero_lt_one h).trans (by simpa using h)).trans k))⟩

public theorem core_exhaust {K : Set ℍ} (h : IsCompact K) :
    ∀ᶠ H in atTop, ∀ τ ∈ K, inCore H τ := by
  have cont := UpperHalfPlane.continuous_im
  have k : Continuous fun z : ℍ => max z.im (1 / z.im) :=
    cont.max (continuous_const.div cont (fun z => z.im_pos.ne'))
  obtain ⟨b,hb⟩ := (h.image k).bddAbove
  filter_upwards [eventually_ge_atTop b] with H hH
  exact fun τ hτ g => (im_le_max τ g).trans ((hb (mem_image_of_mem _ hτ)).trans hH)

lemma reduce_core (G : Subgroup SL(2, ℤ)) [G.FiniteIndex] (n : IsNeat G) (H : ℝ) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ τ, inCore H τ → ∃ g : G, g.val • τ ∈ K := by
  obtain ⟨D⟩ := OAI.NumberTheory.Transcendence.MixedTate.Rankin.exists_domain G (fun _ m _ => n.free m)
  obtain ⟨S,sub⟩ := D.covered
  refine ⟨⋃ g ∈ S, (g • ·) '' truncatedFundamentalDomain H,
    S.finite_toSet.isCompact_biUnion (fun g _ =>
      (isCompact_truncatedFundamentalDomain _).image (continuous_const_smul _)),
    fun τ h => ?_⟩
  obtain ⟨g,m⟩ := (D.unique τ).exists
  obtain ⟨a,ha,z,hz,e⟩ := mem_iUnion₂.mp (sub m)
  refine ⟨g, mem_iUnion₂.mpr ⟨a,ha,z,⟨hz,?_⟩,e⟩⟩
  rw [show z = (a⁻¹ * g.val) • τ by rw [mul_smul, ← e]; exact (inv_smul_smul a z).symm]
  exact h _

public theorem core_reduce (H : ℝ) : ∃ K : Set ℍ, IsCompact K ∧
    ∀ τ, inCore H τ → ∃ γ : Γ(3), γ.val • τ ∈ K :=
  reduce_core _ (IsNeat.gamma le_rfl le_rfl) _

variable [Hull] [Hoist] (R : LevelThreeModel) (r : Roof R.p)

public theorem core_q {τ τ' : ℍ} (h : r.q τ = r.q τ') (H : ℝ) :
    inCore H τ ↔ inCore H τ' := by
  obtain ⟨g,-,rfl⟩ := (fiber R r τ τ').mp h
  exact (core_smul ..).symm

public theorem core_lift (H : ℝ) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ τ, inCore H τ → ∃ z ∈ K, r.q z = r.q τ := by
  obtain ⟨K,c,h⟩ := reduce_core _ (IsNeat.gamma le_rfl (sub R r)) H
  refine ⟨K,c,fun τ t => ?_⟩
  obtain ⟨g,m⟩ := h τ t
  exact ⟨_,m,((fiber R r _ _).mpr ⟨_,g.property,rfl⟩).symm⟩

end DoubleLeakage
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
