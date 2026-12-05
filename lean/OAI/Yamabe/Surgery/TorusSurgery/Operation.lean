module

public import OAI.Yamabe.Surgery.TorusSurgery.OperationData
import OAI.Yamabe.Surgery.TorusSurgery.Gluing
import OAI.Yamabe.Manifolds.AtlasConstruction

namespace OAI

noncomputable section

open Set Filter
open scoped Topology
open Yamabe.Manifolds

namespace Yamabe.Surgery.TorusSurgery

namespace Gluing

variable {X Y : Type} [TopologicalSpace X] [Space X]

/-! Each of the two parametrizations is an atlas patch. Postcompose
with local coordinates to get an actual BasedAtlas. -/

namespace TwoChartAtlas

variable (g : TwoChartAtlas X Y)

private def p (i : Bool) : Patch Y X := ⟨g.target i, (g.chartEquiv i).symm, g.chartEquiv i⟩

private theorem target_p (i : Bool) : (g.p i).tgt = g.domain i := by
  change (g.chartEquiv i).symm '' ((g.chartEquiv i).symm ⁻¹' g.domain i) = _
  exact image_preimage_eq _ (g.chartEquiv i).symm.surjective

private theorem fits (i j : Bool) : (g.p i).Fits ⊤ (g.p j) := by
  rintro x ⟨hi,hj⟩
  rw [g.target_p] at hi
  exact (g.compat i j x hi hj).smoothAt.smoothWithin

private def i (y : Y) : Bool := (g.cover y).choose
private def center (y : Y) := (g.p (g.i y)).forward y

variable [TopologicalSpace Y] (h : g.ChartCompatibility)

include h in
private theorem topo (i : Bool) : (g.p i).Topological :=
  ⟨h.ot i, fun _ _ => (g.chartEquiv i).apply_symm_apply _, h.symm i,
    by rw [g.target_p]; exact h.cont i⟩

variable {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Unparameterized X] [RegularModel X ⊤]

private def c (y : Y) : Patch Y E :=
  (g.p (g.i y)).trans (coordPatch (g.center y))

include h

private theorem based : BasedAtlas ⊤ g.c where
  mem y := ⟨(g.cover y).choose_spec, RegularModel.mem ⊤ (g.center y)⟩
  regular y :=
    (g.topo h _).regular_trans (by rw [g.target_p]; exact g.isOpen_domain _)
      (regular_coordPatch ⊤ _)
  fits y z :=
    ((g.fits _ _).trans_left (ok_coordPatch ⊤ (g.center y))).trans_right
      (ok_coordPatch ⊤ (g.center z))

private theorem full [Boundaryless X] :
    letI := (g.based h).space
    letI := (g.based h).model
    Boundaryless Y := by
  refine (g.based h).full (fun y => ?_)
  have t : (coordPatch (g.center y)).tgt ∈ 𝓝 ((g.c y).forward y) := by
    rw [tgt_coordPatch]
    exact Boundaryless.inside (g.center y)
  rw [← nhdsWithin_eq_nhds.mpr t]
  exact (regular_coordPatch ⊤ _).trans_mem
    (by rw [g.target_p]; exact g.isOpen_domain _)
    ((g.c y).maps_forward ((g.based h).mem y))

private theorem localDiffeomorphismAt (j : Bool) {x : X} (hx : x ∈ g.domain j) :
    letI := (g.based h).space
    LocalDiffeomorphismAt ⊤ (g.chartEquiv j) x := by
  let := (g.based h).space
  have ok : (g.p j).Compatible ⊤ := (g.based h).ok_of_fits (g.topo h j)
    (fun y => (g.fits _ j).trans_left (ok_coordPatch ⊤ (g.center y)))
    (fun y => (g.fits j _).trans_right (ok_coordPatch ⊤ (g.center y)))
  have hy : g.chartEquiv j x ∈ (g.p j).source := by
    change (g.chartEquiv j).symm (g.chartEquiv j x) ∈ g.domain j
    rwa [Equiv.symm_apply_apply]
  have hl : LocalDiffeomorphismAt ⊤ (g.chartEquiv j) ((g.chartEquiv j).symm (g.chartEquiv j x)) :=
    (ok.localInverseAt hy (by rw [g.target_p]; exact (g.isOpen_domain _).mem_nhds hy)).symm.localDiffeomorphismAt
  rwa [Equiv.symm_apply_apply] at hl

end TwoChartAtlas

variable {Z : Type} [TopologicalSpace Z] [Space Z] [T2Space X]
  {S : TorusSurgery X Z}

/-- The two charts are the marking off the core and the new tube
(reparametrized by the old tube, extended to an arbitrary bijection).
Their overlap transition is twist in tube coordinates. -/
private theorem charts (h : S.SurgeryConditions) (m : X ≃ Y) :
    ∃ g : TwoChartAtlas X Y, g.chartEquiv false = m ∧ g.domain false = S.coreᶜ ∧
      ∀ z ∈ S.zone, S.tube z ∈ g.domain true ∧
        g.chartEquiv true (S.tube z) = m (S.tube (S.twist z)) := by
  obtain ⟨b,hb⟩ := exists_perm h
  let n := b.trans m
  let e (i : Bool) := cond i n m
  let dom (i : Bool) := cond i (S.tube '' S.zone) S.coreᶜ
  have eqz (z : Z) (hz : z ∈ S.zone) :
      n (S.tube z) = m (S.tube (S.twist z)) := congrArg m (hb z hz)
  have overlap (x : X) (hx : x ∈ dom true) (hy : m.symm (n x) ∉ S.core) :
      LocalDiffeomorphismAt ⊤ (m.symm ∘ n) x := by
    obtain ⟨z,hz,rfl⟩ := hx
    rw [eqz z hz,Equiv.symm_apply_apply] at hy
    have na : z ∉ S.axis := fun ha => hy (mem_image_of_mem _ (h.twist_axis.mapsTo ha))
    refine LocalDiffeomorphismAt.of_comp_right ?_ (h.tube_localDiffeomorphismAt z hz)
    refine ((h.tube_localDiffeomorphismAt _ (h.twist_bij.mapsTo hz)).comp (h.twist_localDiffeomorphismAt z ⟨hz,na⟩)).congr ?_
    filter_upwards [h.zone_open.mem_nhds hz] with w hw
    simp only [Function.comp_apply, eqz w hw, Equiv.symm_apply_apply]
  refine ⟨⟨dom,e,?_,?_,?_⟩, rfl, rfl,
    fun z hz => ⟨mem_image_of_mem _ hz, eqz z hz⟩⟩
  · rintro (_|_)
    · exact h.core_compact.isClosed.isOpen_compl
    · exact tube_open h h.zone_open Subset.rfl
  · intro y
    by_cases c : m.symm y ∈ S.core
    · obtain ⟨w,hw,ew⟩ := c
      obtain ⟨z,hz,rfl⟩ := h.twist_axis.surjOn hw
      have eq : n (S.tube z) = y := by
        rw [eqz z (h.axis_sub hz), ew, Equiv.apply_symm_apply]
      refine ⟨true,z,h.axis_sub hz,?_⟩
      exact n.injective (eq.trans (n.apply_symm_apply _).symm)
    exact ⟨false,c⟩
  · intro i j x hx hy
    by_cases hij : i = j
    · subst j
      exact LocalDiffeomorphismAt.id.congr (Eventually.of_forall (fun _ => (e i).symm_apply_apply _))
    cases i <;> cases j
    · exact (hij rfl).elim
    · change LocalDiffeomorphismAt ⊤ (n.symm ∘ m) x
      have eq (w : X) : m.symm (n (n.symm (m w))) = w := by
        rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
      have l := overlap (n.symm (m x)) hy (by rw [eq]; exact hx)
      rw [← eq x]
      exact (l.of_left (g := n.symm ∘ m) (Eventually.of_forall fun w => by
        simp only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply])).symm.localDiffeomorphismAt
    · exact overlap x hx hy
    · exact (hij rfl).elim

private theorem build [T2Space Z] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Model X E] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X]
    [SecondCountableTopology X] (h : S.SurgeryConditions) (m : X ≃ Y) :
    Nonempty (S.Operation E) := by
  obtain ⟨g,em,dom,tube⟩ := charts h m
  let := g.top
  have ok : g.ChartCompatibility := g.ok_top
  let := (g.based ok).space
  let := (g.based ok).model
  have d : S.IsSurgeryMarking m := by
    constructor
    · intro x hx
      rw [← em]
      exact g.localDiffeomorphismAt ok false (dom.symm ▸ hx)
    · intro z hz
      refine ((g.localDiffeomorphismAt ok true (tube z hz).1).comp (h.tube_localDiffeomorphismAt z hz)).congr ?_
      filter_upwards [h.zone_open.mem_nhds hz] with w hw using (tube w hw).2.symm
  have := compact h d
  have := t2 h d
  have := g.second ok
  have := (g.based ok).plain
  have := (g.based ok).reg
  let := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  exact ⟨⟨MeasuredManifold.of Y, (inferInstance : CompactSpace Y), g.full ok, m, d⟩⟩

end Gluing

variable {X Z : Type}
  [TopologicalSpace X] [Space X] [TopologicalSpace Z] [Space Z]
  [T2Space Z] {S : TorusSurgery X Z} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Model X E] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X]

omit [FiniteDimensional ℝ E] in
public theorem SurgeryConditions.exists_operation (h : S.SurgeryConditions) : Nonempty (S.Operation E) :=
    Gluing.build h (Equiv.refl X)

/-- Perform the surgery. -/
public noncomputable def SurgeryConditions.operate (h : S.SurgeryConditions) : S.Operation E :=
    h.exists_operation.some

end Yamabe.Surgery.TorusSurgery

end

end OAI
