module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Driver

/-!
# Low assembly interface for the geometric fuel argument
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

open Gr
variable {A G : Space k} [Gr A] [Gr G]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]

def Cell (X : Space k) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι), Nat.card ι = n ∧ ∃ j : X ⟶ AffSpace (pt k) ι, OpenImm j

structure Mover (d : Driver G A) (a : Ac (G.perfection p) X)
    (s : Set X.Pt) (g m : ℕ) : Prop where
  cells : ∃ w, Cell G g ∧ Cell A w ∧ g = w + Nat.card d.J
  affine : IsAffine A
  split : Splits d.ker
  approx (N : ℤ) : ∃ Q : FreeRep G, Q.High N
  pq : PerfectQP X
  twists {Q : FreeRep G} (R : Twist p a Q) :
    Zariski (Q.U.perfection p) → PerfectQP (Q.B.perfection p) → PerfectQP R.T
  basic : Stable a s
  height (x : X.BasePts) : ratPt x ∉ s → m ≤ dimSet (a.orbitSet x)
  small (x : X.BasePts) : (ptMap (d.f.perfection p) '' (a.stabilizerSet x)).Finite

def Power (b : Book k) : Prop :=
  ∀ {G A X : Space k} [Gr G] [Gr A] (d : Driver G A) (a : Ac (G.perfection p) X)
    (s : Set X.Pt) (g m : ℕ), Mover p d a s g m →
    ∀ P : Space k, PerfectQP P →
      Supports p b (a.prod (.trivial _ P)) (ptMap prod.fst ⁻¹' s) g m

end OAI.NumberTheory.Langlands.LatticeModifications.Support

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

open Gr

class Helper (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k] : Prop where
  qp {X : Space k} {ι : Type} [Finite ι] {j : X ⟶ AffSpace (pt k) ι} :
    OpenImm j → QP X
  pq (X : Space k) [QP X] : PerfectQP (X.perfection p)
  prod {X Y : Space k} : PerfectQP X → PerfectQP Y → PerfectQP (X ×ₛ Y)
  scheme {X : Space k} : PerfectQP X → IsScheme X
  twist {G X : Space k} [Gr G] [QP G] (a : Ac (G.perfection p) X) (Q : FreeRep G) :
    PerfectQP X → Nonempty (Twist p a Q)
  join {G X P : Space k} [Gr G] [QP G] {a : Ac (G.perfection p) X} {Q : FreeRep G} :
    PerfectQP X → PerfectQP P → (∀ R : Twist p a Q, PerfectQP R.T) →
    ∀ R : Twist p (a.prod (.trivial _ P)) Q, PerfectQP R.T
  tone {G A : Space k} [Gr G] [Gr A] [QP G] [QP A] (d : Driver G A) (Q : FreeRep G) :
    IsAffine A → ∃ z : Tone d.stride Q, Nat.card z.J = Nat.card d.J
  pair {Y : Space k} {s t : Set Y.Pt} :
    PerfectQP Y → IsClosed s → IsClosed t → s ⊆ t → Nonempty (Pair p Y s t)
  reflect {X Y D : Space k} {j : X ⟶ Y} (a : D ⟶ Y) :
    PerfectQP D → ClosedImm j → (∀ x, ptFn a x ∈ Set.range (ptFn j)) → ∃ b, b ≫ j = a

end OAI.NumberTheory.Langlands.LatticeModifications.Support
