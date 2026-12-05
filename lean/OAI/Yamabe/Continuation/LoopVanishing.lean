module

public import OAI.Yamabe.Continuation.LocalSplitting
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import OAI.Yamabe.Continuation.CohomologyEquivalence
import OAI.Yamabe.Continuation.InvariantCocycles
import OAI.Yamabe.Cohomology.HomotopyInvariance
import OAI.Yamabe.Continuation.VanishingCriterion
import OAI.Yamabe.Continuation.DeckDescent
import OAI.Yamabe.Continuation.KernelAcyclicity
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.IsUniformGroup.Defs

namespace OAI

/-!
# Connected-kernel factorization
-/

namespace Yamabe.Continuation.RationalCohomology.Deck

open Topology TopologicalSpace Function Filter Set

/-- Strong local contractibility ascends through a local homeomorphism. -/
theorem slc {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [StronglyLocallyContractibleSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) :
    StronglyLocallyContractibleSpace X where
  contractible_basis x := by
    rw [hasBasis_self]
    intro t ht
    obtain ⟨U, hU, he⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hf x
    have := he.stronglyLocallyContractibleSpace
    let u : U := ⟨x, mem_of_mem_nhds hU⟩
    have eq : map Subtype.val (𝓝 u) = 𝓝 x :=
      (map_nhds_subtype_val u).trans (nhdsWithin_eq_nhds.mpr hU)
    rw [← eq, mem_map] at ht
    obtain ⟨s, ⟨hs, hc⟩, hst⟩ := (contractible_basis u).mem_iff.mp ht
    refine ⟨Subtype.val '' s, ?_, (IsEmbedding.subtypeVal.homeomorphImage s).contractibleSpace_iff.mp hc,
      image_subset_iff.mpr hst⟩
    rw [← eq, mem_map]
    exact mem_of_superset hs (subset_preimage_image _ _)

theorem met (A : Type*) [TopologicalSpace A] [Group A] [IsTopologicalGroup A]
    [FirstCountableTopology A] [T0Space A] : MetrizableSpace A := by
  let : UniformSpace A := IsTopologicalGroup.rightUniformSpace A
  have : (uniformity A).IsCountablyGenerated := comap.isCountablyGenerated _ _
  exact ⟨⟩

variable {E G : Type} [TopologicalSpace E] [Group E] [IsTopologicalGroup E]
    [TopologicalSpace G] [Group G]

theorem sectionThrough (p : E →ₜ* G) (hp : HasLocalSections p) (x : E) :
    ∃ (U : Set G), IsOpen U ∧ ∃ (h : p x ∈ U) (s : C(U,E)),
      (∀ u : U, p (s u) = u.val) ∧ s ⟨p x, h⟩ = x := by
  obtain ⟨U, hU, hx, s, hs⟩ := hp (p x)
  let u₀ : U := ⟨p x, hx⟩
  refine ⟨U, hU, hx, ⟨fun u => x * (s u₀)⁻¹ * s u, continuous_const.mul s.continuous⟩, fun u => ?_,
    inv_mul_cancel_right x (s u₀)⟩
  change p (_ * s u) = _
  rw [map_mul, map_mul, map_inv, hs, hs]
  exact (congrArg (· * u.val) (mul_inv_cancel (p x))).trans (one_mul _)

/-- If the kernel shrinks to an open subgroup, local sections for the composite
give local charts for the smaller quotient. -/
theorem charts (p : E →ₜ* G) (hp : HasLocalSections p)
    {A : Type} [TopologicalSpace A] [Group A] (q : E →ₜ* A) (f : A →ₜ* G)
    (comp : ∀ x, f (q x) = p x) (surj : Surjective q) (qo : IsOpenMap q)
    (openKer : IsOpen {k : p.ker | q k = 1}) :
    HasLocalSections q ∧ IsLocalHomeomorph f := by
  suffices h : ∀ a : A, ∃ V : Set A, IsOpen V ∧ a ∈ V ∧ IsOpenEmbedding (V.domRestrict f) ∧
      ∃ t : C(V,E), ∀ v : V, q (t v) = v.val by
    constructor
    · intro a
      obtain ⟨V, hV, ha, _, ht⟩ := h a
      exact ⟨V, hV, ha, ht⟩
    · rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
      intro a
      obtain ⟨V, hV, ha, he, _⟩ := h a
      exact ⟨V, hV.mem_nhds ha, he⟩
  rintro a
  obtain ⟨x, rfl⟩ := surj a
  obtain ⟨U, hU, hx, s, hs, hsx⟩ := sectionThrough p hp x
  let V := range (fun u => q (s u))
  -- show V open
  have hV : IsOpen V := by
    let W := p ⁻¹' U
    have hW : IsOpen W := hU.preimage p.continuous
    let u (y : W) : U := ⟨p y, y.property⟩
    have cu : Continuous u := (p.continuous.comp continuous_subtype_val).subtype_mk _
    let d (y : W) : p.ker := ⟨(s (u y))⁻¹ * y.val, by
      change p _ = 1
      rw [map_mul, map_inv, hs]
      exact inv_mul_cancel _⟩
    have cd : Continuous d := ((s.continuous.comp cu).inv.mul continuous_subtype_val).subtype_mk _
    let T := d ⁻¹' {k : p.ker | q k = 1}
    have mem (y : W) : y ∈ T ↔ q (s (u y)) = q y := by
      change q ((s (u y))⁻¹ * y.val) = 1 ↔ _
      rw [map_mul, map_inv, inv_mul_eq_one]
    have eq : V = (q ∘ Subtype.val) '' T := by
      apply Subset.antisymm
      · rintro _ ⟨b, rfl⟩
        let y : W := ⟨s b, by rw [show W = p ⁻¹' U from rfl, mem_preimage, hs]; exact b.property⟩
        exact ⟨y, (mem y).mpr (congrArg _ (congrArg _ (Subtype.ext (hs b)))), rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨_, (mem y).mp hy⟩
    rw [eq]
    exact (qo.comp hW.isOpenMap_subtype_val) T (openKer.preimage cd)
  -- register inverse chart
  have fmap : MapsTo f V U := by
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [comp, hs]
    exact u.property
  let e : V ≃ₜ U := {
    toFun v := ⟨f v, fmap v.property⟩
    invFun u := ⟨q (s u), ⟨u, rfl⟩⟩
    left_inv := by
      rintro ⟨_, u, rfl⟩
      refine Subtype.ext (congrArg q (congrArg s (Subtype.ext ?_)))
      exact (comp _).trans (hs u)
    right_inv u := Subtype.ext ((comp _).trans (hs u))
    continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (q.continuous.comp s.continuous).subtype_mk _
  }
  exact ⟨V, hV, ⟨_, congrArg q hsx⟩,
    hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding,
    ⟨s ∘ e, s.continuous.comp e.continuous⟩, fun v => congrArg Subtype.val (e.symm_apply_apply v)⟩

/-- Connected-kernel factorization by quotienting by the identity component
of the kernel. -/
theorem factor [MetrizableSpace E] [PathConnectedSpace E] [T1Space G]
    (p : E →ₜ* G) (hp : HasLocalSections p) [LocallyPathConnectedSpace p.ker] :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : Group A) (_ : IsTopologicalGroup A)
      (_ : MetrizableSpace A) (_ : PathConnectedSpace A) (q : E →ₜ* A) (f : A →ₜ* G),
      (∀ x, f (q x) = p x) ∧ HasLocalSections q ∧ IsOpenMap q ∧ IsLocalHomeomorph f ∧
      Nonempty (pathComponent (1 : p.ker) ≃ₜ q.ker) := by
  let K := p.ker
  let N := (Subgroup.connectedComponentOfOne K).map K.subtype
  have leNK : N ≤ p.ker := by
    rintro _ ⟨k, _, rfl⟩
    exact k.property
  have : IsClosed (N : Set E) := by
    have cl : IsClosed (K : Set E) := isClosed_singleton.preimage p.continuous
    exact cl.isClosedMap_subtype_val _ isClosed_connectedComponent
  have : N.Normal := by
    constructor
    rintro _ ⟨k, hk, rfl⟩ x
    let c (k : K) : K := ⟨x * k.val * x⁻¹, by
      change p _ = 1
      rw [map_mul, map_mul, show p k = 1 from k.property, mul_one, map_inv, mul_inv_cancel]⟩
    have cc : Continuous c :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    have c1 : c 1 = 1 := Subtype.ext (by change x*1*x⁻¹ = 1; rw [mul_one, mul_inv_cancel])
    have hck := cc.mapsTo_connectedComponent 1 hk
    rw [c1] at hck
    exact ⟨c k, hck, rfl⟩
  let A := E ⧸ N
  have quot := QuotientGroup.isQuotientMap_mk N
  let q : E →ₜ* A := ⟨QuotientGroup.mk' N, quot.continuous⟩
  have ker : q.ker = N := QuotientGroup.ker_mk' N
  let f₀ : A →* G := QuotientGroup.lift N p.toMonoidHom leNK
  have lift (x : E) : f₀ (q x) = p x := QuotientGroup.lift_mk N leNK x
  let f : A →ₜ* G := ⟨f₀, quot.continuous_iff.mpr (by
    change Continuous (f₀ ∘ q)
    rw [show f₀ ∘ q = p from funext lift]
    exact p.continuous)⟩
  have openKer : IsOpen {k : p.ker | q k = 1} := by
    have eq : {k : p.ker | q k = 1} = pathComponent 1 := by
      rw [pathComponent_eq_connectedComponent]
      ext k
      change k.val ∈ q.ker ↔ _
      rw [ker]
      change k.val ∈ Subtype.val '' connectedComponent (1 : p.ker) ↔ _
      constructor
      · rintro ⟨y, hy, e⟩
        exact (Subtype.ext e : y = k) ▸ hy
      · exact fun h => ⟨k, h, rfl⟩
    rw [eq]
    exact IsOpen.pathComponent _
  obtain ⟨sq, hf⟩ := charts p hp q f lift quot.surjective QuotientGroup.isOpenMap_coe openKer
  refine ⟨A, inferInstance, inferInstance, inferInstance, met A,
    quot.surjective.pathConnectedSpace quot.continuous, q, f, lift, sq, QuotientGroup.isOpenMap_coe, hf, ?_⟩
  rw [ker, pathComponent_eq_connectedComponent]
  exact ⟨IsEmbedding.subtypeVal.homeomorphImage (connectedComponent (1 : p.ker))⟩

end Yamabe.Continuation.RationalCohomology.Deck

namespace Yamabe.Continuation.RationalCohomology.Deck

open TopologicalSpace Function Yamabe.Cohomology.AlexanderSpanier

theorem covering_surjective {X G : Type}
    [TopologicalSpace X] [Group X] [IsTopologicalGroup X] [PathConnectedSpace X]
    [TopologicalSpace G] [Group G] [MetrizableSpace G]
    (f : X →ₜ* G) (hf : IsLocalHomeomorph f) (hs : Surjective f) :
    Surjective (H.pull ⟨f, f.continuous⟩) := by
  let : CommGroup f.ker := { (inferInstance : Group f.ker) with
    mul_comm g h := Subtype.ext (central f hf h g)
  }
  let p : C(X,G) := ⟨f, f.continuous⟩
  let t (g : f.ker) : C(X,X) := ⟨(g.val * ·), continuous_const.mul continuous_id⟩
  have t1 : t 1 = .id X := ContinuousMap.ext fun x => one_mul x
  have tm (g h) : t (g*h) = (t g).comp (t h) :=
    ContinuousMap.ext fun x => mul_assoc g.val h.val x
  -- Equivariant homotopy by right translation along a path.
  have hom (a) (ha : (cochainComplex X).d a = 0) (g) :
      ∃ z, (cochainComplex X).d z = cochainComplex.pull (t g) a - a ∧
        ∀ h, cochainComplex.pull (t h) a = a → cochainComplex.pull (t h) z = z := by
    let γ : Path (1 : X) g.val := PathConnectedSpace.somePath _ _
    let F : (ContinuousMap.id X).Homotopy (t g) := {
      toFun w := w.2 * γ w.1
      continuous_toFun := continuous_snd.mul (γ.continuous.comp continuous_fst)
      map_zero_left x := by change x * γ 0 = x; rw [γ.source, mul_one]
      map_one_left x := by change x * γ 1 = _; rw [γ.target]; exact central f hf g x
    }
    refine ⟨cochainComplex.slant (cochainComplex.pull F.toContinuousMap a), ?_, fun h hh => ?_⟩
    · simpa only [ha, map_zero, add_zero, cochainComplex.pull_id] using cochainComplex.d_slant_pull F a
    · have eq : F.toContinuousMap.comp (.prodMap (.id _) (t h)) = (t h).comp F.toContinuousMap :=
        ContinuousMap.ext fun w => mul_assoc h.val w.2 (γ w.1)
      rw [cochainComplex.pull_slant, ← cochainComplex.pull_comp, eq, cochainComplex.pull_comp, hh]
  intro x
  obtain ⟨c, hc, rfl⟩ := (cochainComplex X).cl_surjective x
  obtain ⟨L, eq, fin⟩ := labels f hf hs
  obtain ⟨b, hb⟩ := invariant t t1 tm L eq fin hom hc
  -- Descend invariant representative.
  have fibers (x y : X) : f x = f y ↔ ∃ g : f.ker, g • y = x := by
    constructor
    · intro h
      exact ⟨⟨x * y⁻¹, by change f _ = 1; rw [map_mul, map_inv, h, mul_inv_cancel]⟩,
        inv_mul_cancel_right x y⟩
    · rintro ⟨g, rfl⟩
      change f (g.val * y) = _
      rw [map_mul, show f g = 1 from g.property, one_mul]
  obtain ⟨u, hu⟩ := Orbit.descends f.ker p hf hs fibers _ hb
  have du : (cochainComplex G).d u = 0 := by
    apply Orbit.pull_injective p hf hs
    rw [← cochainComplex.d_pull, hu, map_zero, map_sub, hc, RationalComplex.d_comp_d, sub_self]
  refine ⟨(cochainComplex G).cl u, ?_⟩
  change H.pull p _ = _
  rw [H.pull_cl _ du, hu, map_sub, RationalComplex.cl_d, sub_zero]

theorem surj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}
    (h : HasLocalSections q) : Surjective q := by
  intro y
  obtain ⟨_, _, hy, s, hs⟩ := h y
  exact ⟨_, hs ⟨y,hy⟩⟩

public theorem result {E G : Type}
    [TopologicalSpace E] [Group E] [IsTopologicalGroup E]
    [MetrizableSpace E] [ContractibleSpace E]
    [TopologicalSpace G] [Group G] [MetrizableSpace G]
    [StronglyLocallyContractibleSpace G]
    (p : E →ₜ* G) (loc : HasLocalSections p) (lc : LocallyPathConnectedSpace p.ker)
    (h : ∀ n : ℤ, 2 ≤ n → (cochainComplex G).Vanishes n) :
    Acyclic (pathComponent (1 : p.ker)) := by
  have acE : Acyclic E := acyclic_iff.mpr ⟨H_one_ne_zero, fun _ a _ =>
    ⟨_, H.eq_smul_point_of_contractible a 1⟩⟩
  obtain ⟨X, t, grp, tg, m, conn, q, f, comp, sq, qo, hf, ⟨e⟩⟩ := factor p loc
  have := slc hf
  have fs : Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := surj loc y
    exact ⟨_, comp x⟩
  have : PathConnectedSpace (pathComponent (1 : p.ker)) := by
    rw [← isPathConnected_iff_pathConnectedSpace]; apply isPathConnected_pathComponent
  have kconn : PathConnectedSpace q.ker := e.surjective.pathConnectedSpace e.continuous
  refine Acyclic.of_homeomorph e (acyclic_ker q sq kconn ?_)
  refine acyclic_iff_pos.mpr fun n hn a ha => ?_
  rcases eq_or_ne n 1 with rfl | hne
  · exact one_injective q (surj sq) qo ha (acE.zero (by decide : (1 : ℤ) ≠ 0) _ (ha.H_pull _))
  obtain ⟨b, rfl⟩ := covering_surjective f hf fs a
  rw [← ha.eq, H.π_pull, h n (by omega) _ ((cochainComplex G).classHasDegree_π _ _), map_zero]

end Yamabe.Continuation.RationalCohomology.Deck

end OAI

namespace OAI

/-!
# Vanishing for a loop component, via covering groups

For the application to the based gauge group, the third iterated loop space
of an S³-factor is required, specifically its trivial component. We know
vanishing above degree one on the *second* loop space. This module passes
to an acyclic covering group, so that the acyclic-kernel theorem suffices
for the third loop space as well. No computation of the component group
of the third loop space is needed.

Key shortcut: a covering homomorphism of path-connected topological groups
induces **surjective** cohomology pullback (Alexander–Spanier with rational
coefficients; metrizable base). We first make a cocycle upstairs invariant
at cochain level, then descend. Invariance is arranged by transfinite
induction on deck transformations, using equivariant chain homotopies
provided by translation paths.
-/

namespace Yamabe.Continuation.RationalCohomology

open TopologicalSpace Yamabe.Cohomology.AlexanderSpanier

/-- If the base has Alexander–Spanier rational cohomology vanishing in degrees ≥ 2, then
the identity loop component (modeled by the kernel component) is acyclic. -/
public theorem acyclic_ker₀ {E G : Type}
    [TopologicalSpace E] [Group E] [IsTopologicalGroup E]
    [MetrizableSpace E] [ContractibleSpace E]
    [TopologicalSpace G] [Group G] [MetrizableSpace G]
    [StronglyLocallyContractibleSpace G]
    (p : E →ₜ* G) (loc : HasLocalSections p) (lc : LocallyPathConnectedSpace p.ker)
    (h : ∀ n : ℤ, 2 ≤ n → (cochainComplex G).Vanishes n) :
    Acyclic (pathComponent (1 : p.ker)) :=
  (Deck.result p loc lc h)

end Yamabe.Continuation.RationalCohomology

end OAI
