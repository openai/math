module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Move

/-!
# A city of windows

The node of operations to be measured can vary with age, as an object
of a tower. Windows give models seeing the node; they also offer the
pricing and refinement structure (a battalion).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open _root_.CategoryTheory AG Space Counter

variable {R : Roster} {S : Shape R} {σ : Type} {P Q : Counter S σ}
  {X : Node R.k}

structure Window (X : Node R.k) (P : Counter S σ) where
  f : P.M.special.space ⟶ X.space
  map : GD.Map P.M.special.gd X.gd f

namespace Window

variable (w : Window X P)

@[instance_reducible] def view := X.over w.map

def gaze : w.view.Map X := X.fromOver _

/-- Compatibility of a downward transition with refinement. -/
def Along {Y : Node R.k} (z : Window Y Q)
    (u : Y.Map X) (p : P.Refine Q) :=
  Nonempty (GD.Transform (p.map.trans w.map) (z.map.trans u.map))

end Window

universe v
structure City (S : Shape R) (σ : Type) {A : Type} [Preorder A] (T : Node.Tower R.k A) where
  cells : A → Type v
  q {a} : cells a → Counter S σ
  win {a} (i : cells a) : Window (T.obj a) (q i)
  moves {a b} (i : cells a) (j : cells b) : Set ((q i).Refine (q j))


namespace City

variable {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {a b : A}
  (C : City S σ T)

def battalion : Battalion S σ :=
  ⟨Sigma C.cells,fun i => C.q i.2,fun i j => C.moves i.2 j.2⟩

abbrev Move (i : C.cells a) (j : C.cells b) :=
  C.battalion.Move ⟨a,i⟩ ⟨b,j⟩

abbrev Script [Finite σ] (i : C.cells a) := (C.q i).desk.Script

class Flourishes : Prop where
  rich : C.battalion.Rich
  ore : C.battalion.Ore
  square ⦃a b : A⦄ ⦃i : C.cells a⦄ ⦃j : C.cells b⦄ (f : C.Move i j) :
    ∃ h : a ≤ b, (C.win i).Along (C.win j) (T.step h) f.ref
  advance ⦃a : A⦄ (i : C.cells a) (b : A) :
    ∃ c ≥ b, ∃ j : C.cells c, Nonempty (C.Move i j)

attribute [instance] Flourishes.rich

lemma healthy [C.Flourishes] (i : C.cells a) :
    (C.q i).Healthy := C.battalion.healthy ⟨_,i⟩

variable {C} [C.Flourishes] {i : C.cells a} {j : C.cells b} (f : C.Move i j)

include f
lemma Move.le : a ≤ b := (Flourishes.square f).choose

lemma Move.along : (C.win i).Along (C.win j) (T.step f.le) f.ref :=
  (Flourishes.square f).choose_spec

end City
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
