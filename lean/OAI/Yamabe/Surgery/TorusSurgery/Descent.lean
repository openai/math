module

public import OAI.Yamabe.Surgery.TorusSurgery.OperationConnected
public import OAI.Yamabe.Surgery.DiscreteConnection.HorizontalSections
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import OAI.Yamabe.Surgery.DiscreteConnection.SimpleConnectivity
import OAI.Yamabe.Manifolds.Space.Local
import Mathlib.Analysis.Convex.Contractible

namespace OAI

open Set Filter
open scoped Topology

namespace Yamabe.Surgery.TorusSurgery

open DiscreteConnection
open Yamabe.Manifolds

variable {X G : Type} [TopologicalSpace X] [Group G] {s : Set X} {A : X → X → G}

/-- Extension across the cores. On a small neighborhood of each missing
point, the given section and a flat trivialization differ by a constant
on the punctured part (by thinness). Thus that trivialization after
adjusting the constant supplies an extension. Compatible by density. -/
private theorem extend (h : Thin s) (hc : IsClosed s) (ha : Flat A univ)
    {p : X → G} (hp : Horizontal A sᶜ p) :
    ∃ P, Horizontal A univ P := by
  have loc (x : X) :
      ∃ t ∈ 𝓝 x, ∃ q, Horizontal A t q ∧ EqOn p q (t \ s) := by
    by_cases hx : x ∈ s
    · obtain ⟨u,hu,r,hr⟩ := ha x trivial
      rw [nhdsWithin_univ] at hu
      obtain ⟨t,ht,sub,hsc⟩ := h x hx u hu
      obtain ⟨y,hy⟩ := hsc.nonempty
      obtain ⟨q,hq,e⟩ := (hr.mono sub).normalize y (p y)
      exact ⟨t,ht,q,hq,
        (hp.mono (show t \ s ⊆ sᶜ from fun _ h => h.2)).eqOn
          (hq.mono sdiff_subset) hsc.2 hy e.symm⟩
    exact ⟨sᶜ,hc.isOpen_compl.mem_nhds hx,p,hp,fun _ _ => rfl⟩
  choose t ht q hq eq using loc
  have horiz (x y : X) (hy : t x ∈ 𝓝 y) :
      ∀ᶠ z in 𝓝 y, q x y * A y z = q x z := by
    have hh := hq x y (mem_of_mem_nhds hy)
    rwa [nhdsWithin_eq_nhds.mpr hy] at hh
  refine ⟨fun x => q x x, fun x _ => ?_⟩
  rw [nhdsWithin_univ]
  filter_upwards [eventually_eventually_nhds.mpr (ht x), horiz x x (ht x)] with y hy e
  refine e.trans ?_
  obtain ⟨z,⟨⟨e1,e2⟩,h1,h2⟩,hz⟩ := mem_closure_iff_nhds.mp (h.dense y) _
    (inter_mem ((horiz x y hy).and (horiz y y (ht y))) (inter_mem hy (ht y)))
  exact mul_right_cancel (e1.trans (((eq x ⟨h1,hz⟩).symm.trans (eq y ⟨h2,hz⟩)).trans e2.symm))

private theorem basis_simple {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Space X] [Model X E] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X]
    (x : X) (u : Set X) (hu : u ∈ 𝓝 x) :
    ∃ s ∈ 𝓝 x, s ⊆ u ∧ IsSimplyConnected s := by
  let i : E → Param (Space.parameters X) × E := fun p => (Space.parameter x,p)
  have ei (y : X) : i (coord x y) = fullChart x y := Prod.ext (Unparameterized.leaf x y) rfl
  have left : LeftInvOn (inverseCoord x) (coord x) (chartSource x) := by
    intro y hy
    change chartInverse x (i (coord x y)) = _
    rw [ei, RegularModel.leftInv ⊤ x hy]
  have cb : ContinuousOn (inverseCoord x) (leafTarget x) := by
    refine ((RegularModel.smoothOn_chartInverse (n := ⊤) x).continuousOn).comp
      (show Continuous i from continuous_const.prodMk continuous_id).continuousOn ?_
    rintro _ ⟨y,hy,rfl⟩
    rw [ei]
    exact mem_image_of_mem _ hy.1
  have mx := RegularModel.mem ⊤ x
  have nt : leafTarget x ∈ 𝓝 (coord x x) := Boundaryless.inside x
  have ht : Tendsto (inverseCoord x) (𝓝 (coord x x)) (𝓝 x) := by
    simpa only [left mx] using ((cb _ (mem_of_mem_nhds nt)).continuousAt nt).tendsto
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem nt (ht hu))
  let t := Metric.ball (coord x x) r
  let s := chartSource x ∩ coord x ⁻¹' t
  have ns := (RegularModel.isOpen ⊤ x).mem_nhds mx
  have cs := (RegularModel.smoothOn_coord (n := ⊤) x).continuousOn
  refine ⟨s, inter_mem ns ((cs x mx).continuousAt ns (Metric.ball_mem_nhds _ hr)),
    fun y hy => ?_, ?_⟩
  · rw [← left hy.1]
    exact (sub hy.2).2
  have aux (p : E) (hp : p ∈ t) :
      inverseCoord x p ∈ s ∧ coord x (inverseCoord x p) = p := by
    obtain ⟨y,hy,rfl⟩ := (sub hp).1
    rw [left hy.1]
    exact ⟨⟨hy.1,hp⟩,rfl⟩
  let e : s ≃ₜ t := {
    toFun := MapsTo.restrict _ _ _ (fun _ h => h.2)
    invFun := MapsTo.restrict _ _ _ (fun p h => (aux p h).1)
    left_inv y := Subtype.ext (left y.property.1)
    right_inv p := Subtype.ext (aux _ p.property).2
    continuous_toFun := (cs.mono inter_subset_left).mapsToRestrict _
    continuous_invFun := (cb.mono (sub.trans inter_subset_left)).mapsToRestrict _
  }
  have : ContractibleSpace t :=
    (convex_ball _ _).contractibleSpace ⟨_,Metric.mem_ball_self hr⟩
  exact e.toHomotopyEquiv.simplyConnectedSpace

private theorem inv_continuous {Y : Type} [TopologicalSpace Y] [Space X] [Space Y]
    (f : X ≃ Y) (y : Y) (h : LocalDiffeomorphismAt ⊤ f (f.symm y)) : ContinuousAt f.symm y := by
  intro s hs
  change f.symm ⁻¹' s ∈ 𝓝 y
  simpa only [Equiv.apply_symm_apply, Equiv.image_eq_preimage_symm] using localDiffeomorphismAt_image_mem h hs

end Yamabe.Surgery.TorusSurgery

namespace Yamabe.Surgery.TorusSurgery

open DiscreteConnection Set
open Yamabe.Manifolds

variable {X Y U V : Type}
  [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
  [TopologicalSpace U] [Space U] [TopologicalSpace V] [Space V]

venues Z E

include E

omit [FiniteDimensional ℝ E] [MeasurableSpace Z] [SecondCountableTopology Z] [LocallyCompactSpace
    Z] [BorelSpace Z] in
public theorem descent_through_tube [Boundaryless Z] [ConnectedSpace Z]
    {S : TorusSurgery X U} {T : TorusSurgery Y V}
    {m : X ≃ Y} {n : Y ≃ Z}
    (hs : S.SurgeryConditions) (ds : S.IsSurgeryMarking m) (as_ : Thin S.axis)
    (ht : T.SurgeryConditions) (dt : T.IsSurgeryMarking n) (mapsTo : Thin T.axis)
    (disj : ∀ u ∈ S.zone, m (S.tube u) ∉ T.core)
    (ext : Set X) (hext : ext = S.coreᶜ ∩ m ⁻¹' T.coreᶜ)
    (clear : ∀ (G : Type) [Group G] (A : X → X → G), Flat A ext →
      Flat (pull A (S.tube ∘ S.twist)) S.zone →
      Flat (pull A (m.symm ∘ T.tube ∘ T.twist)) T.zone →
      ∃ p, Horizontal A ext p) :
    SimplyConnectedSpace Z := by
  apply DiscreteConnection.Monodromy.simply basis_simple
  intro G _ A ha
  let e := m.trans n
  let c := e ∘ S.tube ∘ S.twist
  have cl (u : U) (hu : u ∈ S.zone) : LocalDiffeomorphismAt ⊤ n ((m ∘ S.tube ∘ S.twist) u) :=
    dt.mark_localDiffeomorphismAt _ (disj _ (hs.twist_bij.mapsTo hu))
  have cc : ContinuousOn c S.zone := fun u hu =>
    (localDiffeomorphismAt_continuous (cl u hu)).comp_continuousWithinAt (ds.new_continuous u hu)

  let K := (e '' S.core) ∪ (n '' T.core)
  have ca : IsClosed (e '' S.core) := by
    rw [hs.mark_core]
    exact (hs.axis_compact.image_of_continuousOn (cc.mono hs.axis_sub)).isClosed
  have cb := (dt.core_compact ht).isClosed
  have thin : Thin K := by
    refine Thin.union ?_ (dt.core_thin ht mapsTo) ca cb ?_
    · rw [hs.mark_core]
      refine as_.image hs.zone_open hs.axis_sub cc (hs.new_injective e) (fun u hu v hv => ?_)
      change (n ∘ (m ∘ S.tube ∘ S.twist)) '' v ∈ _
      rw [image_comp]
      exact localDiffeomorphismAt_image_mem (cl u (hs.axis_sub hu))
        (localDiffeomorphismAt_image_mem (ds.new_localDiffeomorphismAt u (hs.axis_sub hu)) hv)
    · rw [Set.disjoint_left]
      rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩ ⟨y,hy,hy'⟩
      exact disj u (hs.axis_sub hu) (n.injective hy' ▸ hy)

  have ce : ContinuousOn e ext := by
    rw [hext]
    intro x hx
    exact ((localDiffeomorphismAt_continuous (dt.mark_localDiffeomorphismAt _ hx.2)).comp
      (localDiffeomorphismAt_continuous (ds.mark_localDiffeomorphismAt x hx.1))).continuousWithinAt
  have cocorner : Flat (pull (pull A e) (m.symm ∘ T.tube ∘ T.twist)) T.zone := by
    have f : pull (pull A e) (m.symm ∘ T.tube ∘ T.twist) = pull A (n ∘ T.tube ∘ T.twist) := by
      funext a b
      simp only [pull, Function.comp_apply, e, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [f]
    exact ha.pull dt.new_continuous (fun _ _ => trivial)
  obtain ⟨p,hp⟩ := clear G _ (ha.pull ce (fun _ _ => trivial))
    (ha.pull cc (fun _ _ => trivial)) cocorner

  have aux (z : Z) (hz : z ∈ Kᶜ) :
      e.symm z ∉ S.core ∧ n.symm z ∉ T.core :=
    ⟨fun h => hz (.inl ⟨_, h, e.apply_symm_apply z⟩),
      fun h => hz (.inr ⟨_, h, n.apply_symm_apply z⟩)⟩
  have me : MapsTo e.symm Kᶜ ext := by
    rw [hext]
    intro z hz
    refine ⟨(aux z hz).1, ?_⟩
    change m (m.symm (n.symm z)) ∉ T.core
    rw [Equiv.apply_symm_apply]
    exact (aux z hz).2
  have ce' : ContinuousOn e.symm Kᶜ := fun z hz =>
    ((inv_continuous m _ (ds.mark_localDiffeomorphismAt _ (aux z hz).1)).comp
      (inv_continuous n z (dt.mark_localDiffeomorphismAt _ (aux z hz).2))).continuousWithinAt
  have p' := hp.pull ce' me
  have f : pull (pull A e) e.symm = A := by
    funext a b
    simp only [pull, Equiv.apply_symm_apply]
  rw [f] at p'
  exact extend thin (ca.union cb) ha p'

end Yamabe.Surgery.TorusSurgery

end OAI

namespace OAI

namespace Yamabe.Surgery.TorusSurgery

open DiscreteConnection Set
open Yamabe.Manifolds

variable {X Y U V : Type}
  [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
  [TopologicalSpace U] [Space U] [TopologicalSpace V] [Space V]

venues Z E

include E

omit [FiniteDimensional ℝ E] [MeasurableSpace Z] [SecondCountableTopology Z] [LocallyCompactSpace
    Z] [BorelSpace Z] in
/-- Simple connectivity after two surgeries reduces to a calculation
of holonomy on the exterior in the original manifold.

`A` gives the flat transport on the exterior. Pullback along each of the
new tubular charts extends as a flat connection even on the filled core.
For convenience, we use an `A` defined even on the core (identified by the
markings), so the pullbacks are just `pull` everywhere.
-/
public theorem simply_after_two [Boundaryless Z] [ConnectedSpace Z]
    {S : TorusSurgery X U} {T : TorusSurgery Y V}
    {m : X ≃ Y} {n : Y ≃ Z}
    (hs : S.SurgeryConditions) (ds : S.IsSurgeryMarking m) (as_ : Thin S.axis)
    (ht : T.SurgeryConditions) (dt : T.IsSurgeryMarking n) (mapsTo : Thin T.axis)
    (disj : ∀ u ∈ S.zone, m (S.tube u) ∉ T.core)
    (ext : Set X) (hext : ext = S.coreᶜ ∩ m ⁻¹' T.coreᶜ)
    (clear : ∀ (G : Type) [Group G] (A : X → X → G), Flat A ext →
      Flat (pull A (S.tube ∘ S.twist)) S.zone →
      Flat (pull A (m.symm ∘ T.tube ∘ T.twist)) T.zone →
      ∃ p, Horizontal A ext p) :
    SimplyConnectedSpace Z :=
  descent_through_tube hs ds as_ ht dt mapsTo disj ext hext clear

end Yamabe.Surgery.TorusSurgery

end OAI
