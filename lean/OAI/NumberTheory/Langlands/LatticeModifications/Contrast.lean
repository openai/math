module

public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Numeric
public import OAI.NumberTheory.Langlands.QCProd
public import OAI.NumberTheory.Langlands.AG.Grass.Kernel
public import OAI.NumberTheory.Langlands.AG.Grass.Lift
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback
public import OAI.NumberTheory.Langlands.AG.SpaceRed

/-!
# Contrast between graph closure and full correspondence

An example in the geometry of §15 (not a separate realization by
lattice functors). The graph and the vertical component are explicit.
We record an identification of the cycles by components as follows:

* They are integral closed subschemes of dimension two.
* They are respectively cut out by b=0 and a=0.
  Here a and b are maps of lines; the correspondence is cut out by
  ba=0, and a=0 is the return condition. Thus on the complement of
  each component the correspondence agrees (as scheme) with the
  other one; off return this is a section of projection, the graph.
* Neither contains the other (point witnesses).

Consequently the first is the closure of the graph, and the cycle of
the correspondence is their sum (generically reduced at both).
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Contrast
open AG Space Euler

variable {k : Type} [Field k]

structure Pair (X : Space k) where
  L : QC.Line X
  M : QC.Line X

namespace Pair
variable {X : Space k} (P : Pair X)

/-- Rank two bundle with given subline L. -/
def bundle := QC.prod P.L.sheaf P.M.sheaf

lemma rank : P.bundle.HasRank 2 :=
  fun _ x => (P.L.isLine x).prod (P.M.isLine x)

abbrev space := Grass P.bundle 1
abbrev π : P.space ⟶ X := Grass.π P.bundle 1
abbrev Q : QC.Line P.space := ProjB.O1 P.bundle
abbrev K : QC.Line P.space :=
  ⟨Grass.K P.bundle 1,Grass.hasRank_K 1 P.rank⟩

/-- Map of lines, subline to varying quotient. -/
def a : (P.L.pull P.π).sheaf ⟶ P.Q.sheaf :=
  (QC.pull P.π).map (QC.inl _ _) ≫ Grass.q _ _

/-- Second-coordinate quotient; a=0 there. -/
def zero : X ⟶ P.space :=
  Grass.lift (𝟙 X) P.bundle P.M.isLine (QC.snd _ _) (fun _ _ b => ⟨(0,b),rfl⟩)

/-- Another pair, for further projective bundle over the first space.
Has exact sequence 0 → Q → bundle → K → 0. -/
def next : Pair P.space := ⟨P.Q,P.K⟩

def pull {Y : Space k} (f : Y ⟶ X) : Pair Y :=
  ⟨P.L.pull f,P.M.pull f⟩

/-- Component over the return locus. -/
def vert : Pair X := P.next.pull P.zero

def up : P.vert.space ⟶ P.next.space :=
  Grass.pullback P.zero P.next.bundle 1

/-- The incidence lives in P.next.space. First map is P.a pulled
back; second map b is P.next.a. -/
def incidence :
    (QC.pull P.next.π).obj (P.L.pull P.π).sheaf ⟶ P.next.Q.sheaf :=
  (QC.pull P.next.π).map P.a ≫ P.next.a

end Pair

variable (k) in
/-- Base projective line. -/
def basePair : Pair (pt k) :=
  ⟨.one _, .one _⟩

variable (k) in
/-- P = O(1) ⊕ O(−1) on projective line. -/
def start : Pair (basePair k).space :=
  ⟨(basePair k).Q,(basePair k).Q.dual⟩

structure IntegralDim (X : Space k) (d : ℕ) : Prop extends ProperDim X d where
  scheme : IsScheme X
  dim_eq : AG.dim X = d
  irred : IrreducibleSpace X.Pt
  red : Reduced X

variable {X : Space k}

structure Components (P : Pair X) : Prop where
  baseIntegral : IntegralDim X 1
  graphIntegral : IntegralDim P.space 2
  vertIntegral : IntegralDim P.vert.space 2
  ambientIntegral : IntegralDim P.next.space 3
  graphClosed : ClosedImm P.next.zero
  vertClosed : ClosedImm P.up
  returnClosed : ClosedImm P.zero
  graph_section : P.next.zero ≫ P.next.π = 𝟙 _
  vert_square : IsPullback P.up P.vert.π P.next.π P.zero
  graph_eq {A : CommAlgCat.{0} k} (y : P.next.space A) :
    y ∈ Set.range P.next.zero.app ↔ P.next.a.appL y = 0
  vert_eq {A : CommAlgCat.{0} k} (y : P.next.space A) :
    y ∈ Set.range P.up.app ↔ P.a.appL (P.next.π.app y) = 0
  return_eq {A : CommAlgCat.{0} k} (y : P.space A) :
    y ∈ Set.range P.zero.app ↔ P.a.appL y = 0
  graph_left : ¬Set.range (ptMap P.next.zero) ⊆ Set.range (ptMap P.up)
  vert_left : ¬Set.range (ptMap P.up) ⊆ Set.range (ptMap P.next.zero)

/-- Additional certificate: at all field points, incidence set is
union; on each principal open, agreement at *all* rings. -/
structure Split (P : Pair X) : Prop where
  field (K : Type) [Field K] [Algebra k K] (y : P.next.space (CommAlgCat.of k K)) :
    P.incidence.appL y = 0 ↔ y ∈ Set.range P.next.zero.app ∨ y ∈ Set.range P.up.app
  left {A : CommAlgCat.{0} k} (y : P.next.space A)
    (ha : Function.Bijective (P.a.appL (P.next.π.app y))) :
    P.incidence.appL y = 0 ↔ y ∈ Set.range P.next.zero.app
  right {A : CommAlgCat.{0} k} (y : P.next.space A)
    (hb : Function.Bijective (P.next.a.appL y)) :
    P.incidence.appL y = 0 ↔ y ∈ Set.range P.up.app

variable {P : Pair X}

def graph (h : Components P) : Cycle P.next.space 2 :=
  [⟨_,h.graphIntegral.toProperDim,P.next.zero,1⟩]

def full (h : Components P) : Cycle P.next.space 2 :=
  ⟨_,h.vertIntegral.toProperDim,P.up,1⟩ :: graph h

/-- Divisor class on ambient space.
For our pair, Q is −B and next.Q is −x in manuscript notation.
Thus λA−μB−(x−A) = (λ+1)A+μQ+next.Q. -/
def pol (P : Pair X) (l mu : ℝ) : R P.next.space :=
  bc P.next.π ((l+1) • bc P.π (c P.L.cls) + mu • c P.Q.cls) + c P.next.Q.cls

/-- For every mu and two successive lambda candidates, for at least
one lambda the graph and full volumes differ. Works for *any* two
direction lines from ambient and any positive weights. -/
def Distinct (h : Components P) : Prop :=
  ∀ l mu : ℝ, ∃ l' ∈ ({l,l+1} : Set ℝ),
    ∀ (E : Fin 2 → QC P.next.space), (∀ i, (E i).HasRank 1) →
      ∀ w, (∀ i, 0 < w i) →
        ∃ j : ℝ, 0 < j ∧
          volume E (graph h) (fun _ => 1) (pol P l' mu) w j ≠
          volume E (full h) (fun _ => 1) (pol P l' mu) w j

variable (k) in
structure Theorem : Prop where
  components : Components (start k)
  split : Split (start k)
  distinct : Distinct components

end OAI.NumberTheory.Langlands.LatticeModifications.Contrast
