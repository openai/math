module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Homotopy.Lifting

/-!
# Products of covering maps

A finite product of covering maps is a covering map. Products preserve simple
connectedness, and a map over the base between universal covers is a
homeomorphism under the connectedness hypotheses below.
-/

@[expose] public noncomputable section

namespace OAI.Topology

open Set

variable {ι : Type}

section

/-! ## Product of coverings -/

variable {X Y : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]

private def piSubtypeHomeomorph (s : ∀ i, Set (X i)) : (univ.pi s) ≃ₜ (∀ i, s i) where
  toFun x i := ⟨x.val i, x.property i trivial⟩
  invFun y := ⟨fun i => (y i).val, fun i _ => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

private def piProdHomeomorph : (∀ i, X i × Y i) ≃ₜ ((∀ i, X i) × (∀ i, Y i)) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun y i := (y.1 i, y.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem isCoveringMap_pi [Finite ι] {f : ∀ i, X i → Y i}
    (h : ∀ i, IsCoveringMap (f i)) :
    IsCoveringMap (fun x : ∀ i, X i => fun i => f i (x i)) := by
  intro y
  have d i := (h i (y i)).1
  choose U hy op op' eq using fun i => (h i (y i)).2
  choose e he using eq
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ∀ i, f i ⁻¹' {y i})
  refine ⟨inferInstance, univ.pi U, fun i _ => hy i, isOpen_set_pi finite_univ (fun i _ => op i),
    isOpen_set_pi finite_univ (s := fun i => f i ⁻¹' U i) (fun i _ => op' i), ?_⟩
  refine ⟨(piSubtypeHomeomorph fun i => f i ⁻¹' U i).trans <| (Homeomorph.piCongrRight e).trans <|
    piProdHomeomorph.trans ((piSubtypeHomeomorph U).symm.prodCongr (.refl _)), fun x => funext fun i => he i _⟩

theorem simplyConnectedSpace_pi [∀ i, SimplyConnectedSpace (X i)] :
    SimplyConnectedSpace (∀ i, X i) := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨inferInstance, fun _ _ => ⟨fun p q => ?_⟩⟩
  exact (Path.Homotopic.pi_proj p).symm.trans
    ((congrArg Path.Homotopic.pi (funext fun _ => Subsingleton.elim ..)).trans
      (Path.Homotopic.pi_proj q))

end

lemma isHomeomorph_of_covering_lift {X Y U : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]
    [ConnectedSpace X] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {p : X → U} {q : Y → U} {g : X → Y} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (hg : Continuous g) (e : ∀ x, q (g x) = p x) : IsHomeomorph g := by
  let x : X := Classical.ofNonempty
  obtain ⟨b, ⟨eb,pb⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨_, hq.continuous⟩ (g x) x (e x).symm
  have r : b ∘ g = _root_.id :=
    hp.eq_of_comp_eq (b.continuous.comp hg) continuous_id
      (funext fun z => (congrFun pb (g z)).trans (e z)) x eb
  have l : g ∘ b = _root_.id :=
    hq.eq_of_comp_eq (hg.comp b.continuous) continuous_id
      (funext fun y => (e (b y)).trans (congrFun pb y)) (g x) (congrArg g eb)
  exact Homeomorph.isHomeomorph (X := X) (Y := Y)
    ⟨⟨g, b, congrFun r, congrFun l⟩, hg, b.continuous⟩

end OAI.Topology
