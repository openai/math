module

public import OAI.Yamabe.Manifolds.AtlasConstruction

namespace OAI

/-!
# Descending a manifold structure

`ChartDescent` gives conditions for constructing a manifold structure on `X`
from a manifold `Z` and a map `q : Z → X` which is a local homeomorphism
on a covering open set `s`. This includes quotients by a free properly
discontinuous group action.

Outline: local sections of `q` already behave like charts to `Z`.
Compose with the charts there to get a based atlas on `X`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Yamabe.Manifolds

universe u

variable {Z : Type*} {X : Type u} [TopologicalSpace Z] [Space Z] [TopologicalSpace X]

/-- Conditions to descend a manifold structure along a local homeomorphism.
The transition condition asks for *some* smooth germ taking one point of a
fiber to another, commuting with the projection. -/
structure ChartDescent (n : ℕ∞) (q : Z → X) (s : Set Z) : Prop where
  isOpen : IsOpen s
  cover : q '' s = univ
  localHomeomorphismAt : ∀ z ∈ s, LocalHomeomorphismAt q z
  trans : ∀ z ∈ s, ∀ w ∈ s, q z = q w →
    ∃ f : Z → Z, f z = w ∧ SmoothAt n f z ∧ q ∘ f =ᶠ[𝓝 z] q

namespace ChartDescent

variable {n : ℕ∞} {q : Z → X} {s : Set Z}
  {a b : OpenPartialHomeomorph Z X}

def patch (a : OpenPartialHomeomorph Z X) : Patch X Z :=
  ⟨a.target, a.symm, a⟩

omit [Space Z] in
theorem tgt_patch : (patch a).tgt = a.source :=
  a.symm.image_source_eq_target

omit [Space Z] in
theorem topo_patch : (patch a).Topological :=
  ⟨a.open_target, fun _ hx ↦ a.right_inv hx, a.symm.continuousOn,
    by rw [tgt_patch]; exact a.continuousOn⟩

def Admits (q : Z → X) (s : Set Z) (a : OpenPartialHomeomorph Z X) : Prop :=
  a.source ⊆ s ∧ q = a

variable (h : ChartDescent n q s)
include h

theorem fits (ha : Admits q s a) (hb : Admits q s b) :
    (patch a).Fits n (patch b) := by
  rintro z ⟨hz, hz'⟩
  rw [tgt_patch] at hz
  change a z ∈ b.target at hz'
  obtain ⟨f, hf, hs, he⟩ := h.trans z (ha.1 hz) (b.symm (a z))
    (hb.1 (b.map_target hz')) (by
      calc
        q z = a z := congrFun ha.2 _
        _ = b (b.symm (a z)) := (b.right_inv hz').symm
        _ = _ := congrFun hb.2.symm _)
  refine (hs.congr_of_eventuallyEq ?_).smoothWithin
  have hm : f z ∈ b.source := hf.symm ▸ b.map_target hz'
  filter_upwards [hs.continuousAt (b.open_source.mem_nhds hm), he] with w hw hew
  have hq : b (f w) = a w :=
    (congrFun hb.2.symm _).trans (hew.trans (congrFun ha.2 _))
  exact (congrArg b.symm hq.symm).trans (b.left_inv hw)

theorem exists_homeo {z : Z} (hz : z ∈ s) :
    ∃ a, z ∈ a.source ∧ Admits q s a :=
  (h.localHomeomorphismAt _ hz).exists_subset (h.isOpen.mem_nhds hz)

theorem exists_target (x : X) :
    ∃ a, Admits q s a ∧ x ∈ a.target := by
  obtain ⟨z, hz, rfl⟩ : x ∈ q '' s := by rw [h.cover]; trivial
  obtain ⟨a, hza, ha⟩ := h.exists_homeo hz
  exact ⟨a, ha, by rw [ha.2]; exact a.map_source hza⟩

def localEquiv (x : X) : OpenPartialHomeomorph Z X := (h.exists_target x).choose

theorem admits_e (x : X) : Admits q s (h.localEquiv x) := (h.exists_target x).choose_spec.1

variable {E : Type u} [Model Z E]

def liftPoint (x : X) : Z := (h.localEquiv x).symm x

def descendedChart (x : X) : Patch X E :=
  (patch (h.localEquiv x)).trans (coordPatch (h.liftPoint x))

variable [Unparameterized Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel Z n]

theorem based : BasedAtlas n h.descendedChart where
  mem x := ⟨(h.exists_target x).choose_spec.2, RegularModel.mem n (h.liftPoint x)⟩
  regular x :=
    topo_patch.regular_trans (by rw [tgt_patch]; exact (h.localEquiv x).open_source)
      (regular_coordPatch n _)
  fits x y :=
    ((h.fits (h.admits_e x) (h.admits_e y)).trans_left
      (ok_coordPatch n _)).trans_right (ok_coordPatch n _)

@[implicit_reducible] def space : Space X := h.based.space
theorem plain : letI := h.space; Unparameterized X := h.based.plain
@[implicit_reducible] def model : letI := h.space; Model X E := h.based.model
theorem reg : letI := h.space; letI := h.model; RegularModel X n := h.based.reg

theorem ok (ha : Admits q s a) : letI := h.space; (patch a).Compatible n :=
  h.based.ok_of_fits topo_patch
    (fun x ↦ (h.fits (h.admits_e x) ha).trans_left (ok_coordPatch n _))
    (fun x ↦ (h.fits ha (h.admits_e x)).trans_right (ok_coordPatch n _))

theorem localDiffeomorphismAt {z : Z} (hz : z ∈ s) : letI :=
    h.space; LocalDiffeomorphismAt n q z := by
  let := h.space
  obtain ⟨a, hza, ha⟩ := h.exists_homeo hz
  have ht : (patch a).tgt ∈ 𝓝 ((patch a).forward (a z)) := by
    change _ ∈ 𝓝 (a.symm (a z))
    rw [tgt_patch, a.left_inv hza]
    exact a.open_source.mem_nhds hza
  have hl : LocalDiffeomorphismAt n a (a.symm (a z)) :=
    ((h.ok ha).localInverseAt (a.map_source hza) ht).symm.localDiffeomorphismAt
  rw [a.left_inv hza] at hl
  exact hl.congr (Eventually.of_forall (congrFun ha.2))

theorem full [Boundaryless Z] : letI := h.space; letI := h.model; Boundaryless X := by
  refine h.based.full (fun x ↦ ?_)
  have ht : (coordPatch (h.liftPoint x)).tgt ∈ 𝓝 ((h.descendedChart x).forward x) := by
    rw [tgt_coordPatch]
    exact Boundaryless.inside (h.liftPoint x)
  rw [← nhdsWithin_eq_nhds.mpr ht]
  exact (regular_coordPatch n _).trans_mem
    (by rw [tgt_patch]; exact (h.localEquiv x).open_source)
    ((h.descendedChart x).maps_forward (h.based.mem x))

end ChartDescent
end Yamabe.Manifolds

end

end

end OAI
