module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Years
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Twist
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

/-!
# Reels: towers of slot nodes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S : Shape R} {a : ℕ} {q q' : Eon}
variable [ReelBase R]

namespace Eon.Valid

variable (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q') (i : R.I)
variable (α : Type) [Finite α]

@[instance_reducible] def node : Node R.k :=
  ⟨(h.reed i α).Y, (h.reed i α).act.gd, h.band i α, h.band_closed i α, h.band_stable i α⟩

def step (e : q ≤ q') (i : R.I) (α : Type) [Finite α] :
    (h'.node i α).Map (h.node i α) :=
  ⟨_,(h.down h' e i α).eqv.map,(h.down_band h' e i α).subset⟩

lemma step_strict : (h.step h' e i α).Strict :=
  h.down_band h' e i α

variable {α} {β : Type} [Finite β]

def recolor (c : β → Option α) : (h.node i β).Map (h.node i α) :=
  ⟨_,(h.fold i c).eqv.map,h.fold_band i c⟩

end Eon.Valid

@[instance_reducible] def Shape.reel (S : Shape R) (i : R.I) (a l : ℕ) (α : Type) [Finite α] :
    Node.Tower R.k (Years S a l) where
  obj y := y.2.1.node i α
  step {x y} e := x.2.1.step y.2.1 e i α
  strict {x y} e := x.2.1.step_strict y.2.1 e i α

variable {l : ℕ}

namespace Lug

variable (Z : Lug S l) (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q')
  (i : R.I) (k : l ≤ q.l) (k' : l ≤ q'.l) (α : Type) [Finite α]

@[instance_reducible] def node : Node R.k :=
  (h.node i α).over (Z.twist (h.reed i α) k).gdMap

def view : (Z.node h i k α).Map (h.node i α) :=
  (h.node i α).fromOver _

lemma view_strict : (Z.view h i k α).Strict := rfl

lemma step_band :
    ptMap (Z.swivel (h.down h' e i α) k' k) ⁻¹' (Z.node h i k α).cap =
      (Z.node h' i k' α).cap := by
  ext x
  change ptMap _ (ptMap _ x) ∈ h.band i α ↔ ptMap _ x ∈ h'.band i α
  rw [← ptMap_comp, Z.swivel_map, ptMap_comp]
  rw [← mem_preimage, h.down_band h' e]

def step : (Z.node h' i k' α).Map (Z.node h i k α) :=
  ⟨_,(Z.swivel_equivariant (h.down h' e i α) k' k).map,(Z.step_band h h' e i k k' α).subset⟩

lemma step_strict : (Z.step h h' e i k k' α).Strict :=
  Z.step_band h h' e i k k' α

@[instance_reducible] def reel (Z : Lug S l) (i : R.I) (a : ℕ) {m : ℕ}
    (le : l ≤ m) (α : Type) [Finite α] :
    Node.Tower R.k (Years S a m) where
  obj y := Z.node y.2.1 i (le.trans y.2.2) α
  step e := Z.step _ _ e _ _ _ _
  strict _ := Z.step_strict ..

end Lug

namespace Drape

variable {T : Trait S} {M : Model (Layer.plain S l) T} (D : Drape M)
variable (h : q.Valid S a) (i : R.I) (k : l ≤ q.l) (α : Type) [Finite α]

def seam : EStamp (M.lug.node h i k α).gd :=
  D.stamp.pull (M.lug.twist_equivariant k).map

end Drape

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
