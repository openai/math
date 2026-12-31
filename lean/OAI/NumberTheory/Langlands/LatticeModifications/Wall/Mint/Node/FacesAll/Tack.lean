module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Faces
public import OAI.NumberTheory.Langlands.AG.EOTint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.FacesPull
import OAI.NumberTheory.Langlands.AG.BindPart
import OAI.NumberTheory.Langlands.AG.EOCut

/-!
# Unsorted faces
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
  {X Y : Node k} {e : EStamp X.gd}

/-- Unsorted faces: without any homogeneity requirement on either side. -/
def FacesAll (e : EStamp X.gd) (x y : X.E) : Prop :=
  ∃ z, tack e z = x - y

variable [BMLaws (Space k)] [CycleAPI k]

lemma FacesAll.tint {Z : Space k} [Zariski Z] {f : X.space ⟶ Z}
    (hf : X.gd.Steady f) (r : A Z) {x y} (h : FacesAll e x y) :
    FacesAll e (EO.tint X.support hf r x) (EO.tint X.support hf r y) := by
  obtain ⟨z,b⟩ := h
  rw [FacesAll, ← map_sub, ← b]
  exact ⟨_,(EO.tint_bind _ _ e.support (X.onSet e.supp).support _ _ _ _).symm⟩

variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

lemma FacesAll.faces {x y} (h : FacesAll e x y) (n) :
    Faces e n x y := by
  obtain ⟨z,b⟩ := h
  rw [Faces, ← b]
  refine ⟨EO.part _ z,EO.part_degree (X.onSet e.supp).closed _ _,?_⟩
  rw [tack, EO.bind_part _ (EO.euler_degree e.closed_supp _)
    _ X.support e.support (X.onSet e.supp).support, add_sub_cancel]

lemma FacesAll.pull [ChargeAPI k] [WK.StackAPI k] {x y} (h : FacesAll e x y)
    {u : Y.Map X} (hu : u.Strict) {d : EStamp Y.gd} (g : (e.pull u.map).Same d) :
    FacesAll d (u.pull x) (u.pull y) := by
  obtain ⟨z,b⟩ := h
  have s := (EStamp.pull_supp u.map e).symm.trans g.supp
  rw [FacesAll, ← map_sub, ← b, pull_tack hu g s]
  exact ⟨_,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
