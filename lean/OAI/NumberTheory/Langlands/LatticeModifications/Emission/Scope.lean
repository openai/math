module

public import OAI.NumberTheory.Langlands.UFrame.Branch
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.LensGrade
import OAI.NumberTheory.Langlands.LatticeModifications.LensLimits

/-!
# Raw ingredients for specialization

For a branched change of coefficients between scenes. A *foot* is a lens
comparing two raw components (the second is allowed to be all components in a
fiber at once); a *scope* assembles feet for one layer of branching.

This will be applied to worlds before considering their price and reading
claims. The key API to identify the arrow on sections is local:
the sail-relation for carriers with both auxiliaries chosen from global wires.
The right notion of compatibility between paths is having common sails on
these, not equality of all details of the lenses.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {G : Type} [AddCommGroup G]
variable {I J : Type}

/-- The raw data compared for each component. -/
structure Rod (K : Ac.{0}) [Tensor K] (G : Type) [AddCommGroup G] where
  B : Bench
  H : Heart
  eye : B.Eye H
  wires : TFun K B.N
  gear : Graded B.N G

namespace Rod
variable (x : Rod K G)

@[instance_reducible]
def atom (c : Atom K G) : Atom x.B.N G := ⟨c.g, x.wires c.aux⟩

abbrev entry (c d : Atom K G) := Ent x.gear x.B.A (x.atom c) (x.atom d)

/-- Active endomorphism of the auxiliary; type of possible denominators. -/
abbrev peg (c : Atom K G) := x.B.Arr (x.atom c).aux (x.atom c).aux

/-- Grade-zero carrier from a possible denominator. -/
def pure (c : Atom K G) (p : x.peg c) : x.entry c c := Ent.ofEq _ _ rfl p

end Rod

variable [Serre.Available.{0}]

/-- A lens compatible with the given gradings and global wires. -/
structure Foot (x : Rod K G) (U : UFrame I) (y : I → Rod K G) where
  lens : Lens x.eye U (fun i => (y i).eye)
  src : lens.From x.wires (fun i => (y i).wires)
  grade : lens.Grade x.gear (fun i => (y i).gear)

namespace Foot
variable {x : Rod K G} {U : UFrame I} {y : I → Rod K G}
variable (F : Foot x U y) (c d : Atom K G)

@[instance_reducible]
def atom : F.lens.Atom G := ⟨c.g, _, _, F.src.cross c.aux⟩

/-- Fraction relation on entries. -/
def Sail (f : x.entry c d) (p : ∀ i, (y i).peg c)
    (g : ∀ i, (y i).entry c d) : Prop :=
  F.grade.EntSail (F.atom c) (F.atom d) f p g

/-- Fraction relation on active endomorphisms of the auxiliary. -/
def Peg (f : x.peg c) (p g : ∀ i, (y i).peg c) : Prop :=
  F.lens.Sail (F.atom c).cross (F.atom c).cross f p g

variable {F c d}

theorem Sail.congr {f p g p' g'} (h : F.Sail c d f p g)
    (hp : ∀ᶠ i in U.f, p i = p' i) (hg : ∀ᶠ i in U.f, g i = g' i) :
    F.Sail c d f p' g' :=
  Lens.Sail.congr h hp hg
theorem Peg.congr {f p g p' g'} (h : F.Peg c f p g)
    (hp : ∀ᶠ i in U.f, p i = p' i) (hg : ∀ᶠ i in U.f, g i = g' i) :
    F.Peg c f p' g' :=
  Lens.Sail.congr h hp hg

theorem Peg.pure {f p g} (h : F.Peg c f p g) :
    F.Sail c c (x.pure c f) p (fun i => (y i).pure c (g i)) := by
  have h₀ : F.grade.CarSail (F.atom c).cross (F.atom c).cross (Car.pure _ _ f) p
      (fun i => Car.pure _ _ (g i)) :=
    Lens.Sail.seq h (F.grade.eta _).rel
  exact h₀.regrade _

end Foot

variable {U : UFrame I} {V : UFrame J}

/-- Collection of comparisons over a branch.
Typically defined even on invalid inputs; see `Scope.Whole`. -/
structure Scope (x : I → Rod K G) (b : U.Branch V) (y : J → Rod K G) where
  good : I → Prop
  foot (i : I) : good i → Foot (x i) (b.over i) y

namespace Scope
variable {x : I → Rod K G} {b : U.Branch V} {y : J → Rod K G} (S : Scope x b y)

def Whole : Prop := ∀ᶠ i in U.f, S.good i

/-- Fraction relation for the branch. The source atoms determine target
atoms using the base map. Test fractions at every good row, up to small sets.
(`b.slice` adjusts target atom indices to make sense everywhere in that row.) -/
def Sail (c d : I → Atom K G) (f : ∀ i, (x i).entry (c i) (d i))
    (p : ∀ j, (y j).peg (c (b.base j)))
    (g : ∀ j, (y j).entry (c (b.base j)) (d (b.base j))) : Prop :=
  ∀ᶠ i in U.f, ∀ h : S.good i, (S.foot i h).Sail (c i) (d i) (f i)
    (b.slice (fun i j => (y j).peg (c i)) p i)
    (b.slice (fun i j => (y j).entry (c i) (d i)) g i)

def Peg (c : I → Atom K G) (f : ∀ i, (x i).peg (c i))
    (p g : ∀ j, (y j).peg (c (b.base j))) : Prop :=
  ∀ᶠ i in U.f, ∀ h : S.good i, (S.foot i h).Peg (c i) (f i)
    (b.slice (fun i j => (y j).peg (c i)) p i)
    (b.slice (fun i j => (y j).peg (c i)) g i)

theorem Peg.pure {S : Scope x b y} {c f p g} (h : S.Peg c f p g) :
    S.Sail c c (fun i => (x i).pure _ (f i)) p (fun j => (y j).pure _ (g j)) := by
  filter_upwards [h] with i hi
  intro e
  refine (hi e).pure.congr (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [b.back i] with _ he
  subst i
  simp

theorem Sail.congr {S : Scope x b y} {c d f p g f' p' g'}
    (h : S.Sail c d f p g)
    (hf : ∀ᶠ i in U.f, f i = f' i)
    (hp : ∀ᶠ j in V.f, p j = p' j)
    (hg : ∀ᶠ j in V.f, g j = g' j) :
    S.Sail c d f' p' g' := by
  filter_upwards [h,hf,b.eventually_iff.mp hp,b.eventually_iff.mp hg] with i hi h1 h2 h3
  intro e
  rw [← h1]
  apply (hi e).congr
  · filter_upwards [b.back i,h2] with _ he h
    subst i
    simpa using h
  · filter_upwards [b.back i,h3] with _ he h
    subst i
    simpa using h

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
