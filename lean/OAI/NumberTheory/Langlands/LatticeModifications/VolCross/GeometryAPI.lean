module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Numeric
public import OAI.NumberTheory.Langlands.AG.StalkDefs
public import OAI.NumberTheory.Langlands.AG.ChowDimension
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.CutExact
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Geometry in the regular-return volume formula

Single interface `GeometryLaw` (discharged in `GeometryClosure`).
-/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space QC

variable {k : Type} [Field k] {U T : Space k}
variable {A B : CommAlgCat.{0} k} {m : ℕ}

/-- Closed immersion cut out by a regular section; specify class of
the bundle. -/
structure Cut (i : T ⟶ U) (c : Pic U) : Prop where
  closed : ClosedImm i
  exists_sec :
    ∃ (L : Line U) (s : L.sheaf.Sec), L.cls = c ∧ L.Regular s ∧
      ∀ ⦃A⦄ (x : U A), x ∈ Set.range i.app ↔ s.eval x = 0

/-- Unique lift over a set of points, i.e. restriction is an
isomorphism there (applied to opens). -/
def IsoOver (f : T ⟶ U) (s : Set U.Pt) : Prop :=
  ∀ {A} (x : U A), (∀ q, point x q ∈ s) → ∃! y, f.app y = x

def outside (f : T ⟶ U) : Set U.Pt := (Set.range (ptMap f))ᶜ

/-- Cycle splitting criterion: off each branch one is on the other alone
with unchanged structure; this covers all points of dimension d. -/
structure Split {V : Space k} (g : T ⟶ U) (v : V ⟶ U) (d : ℕ) : Prop where
  closed_left : ClosedImm g
  closed_right : ClosedImm v
  left : IsoOver g (outside v)
  right : IsoOver v (outside g)
  cover (p : U.Pt) : iDim p = d → p ∈ outside v ∨ p ∈ outside g

namespace Inc

/-- Local regular-sequence witness (on some list of generators). -/
def RegularAt {M : QC U} (X : Line U) (a : M ⟶ X.sheaf) (x : U A) : Prop :=
  ∃ (e : X.Frame x) (l : List (M.obj x)),
    Submodule.span A {v | v ∈ l} = ⊤ ∧
    RingTheory.Sequence.IsWeaklyRegular A (l.map (fun v => e.coeff (a.app x v)))

end Inc

/-- Image is invertible: factorization through a line as surjection
followed by injection. On schemes, on pullback of the return section this says the
preimage of Z is a Cartier divisor (the image is the ideal twisted by X). -/
def InvertibleImage {M N : QC U} (a : M ⟶ N) : Prop :=
  ∃ (L : Line U) (q : M ⟶ L.sheaf) (h : L.sheaf ⟶ N), Surjective q ∧ Mono h ∧ q ≫ h = a

namespace Frame
open Euler (ProperDim)

variable (F : Frame m U)

/-- Regular return hypotheses, allowing dimension bounds instead of purity.
The last two fields are the codimension and regularity hypotheses; the
regular sequence is required in every stalk where α is not onto. -/
structure Regular : Prop where
  pos : 0 < m
  good : ProperDim U (2 * m)
  dimZ : AG.dim F.Z ≤ m
  seq (p : U.Pt) :
    Function.Surjective (F.alpha.app (stalkPoint p)) ∨
      Inc.RegularAt F.x.X F.alpha (stalkPoint p)

/-- Terminal property of blowing up, phrased via the section.
Testing on schemes would suffice. -/
structure Blowup : Prop where
  invertible : InvertibleImage ((QC.pull F.π).map F.alpha)
  terminal {T : Space k} (f : T ⟶ U) :
    InvertibleImage ((QC.pull f).map F.alpha) → ∃! g, g ≫ F.π = f

/-- Graph is blowup; degree data and exceptional cut. -/
structure Geometry : Prop where
  goodZ : ProperDim F.Z m
  closedZ : ClosedImm F.z
  openZ : IsOpen (outside F.z)
  topZ (p : U.Pt) : iDim p = ((2 * m : ℕ) : ℤ) → p ∈ outside F.z
  sameZ : Pic.pull F.z F.x.X.cls = Pic.pull F.z F.y.X.cls
  goodG : ProperDim F.G (2 * m)
  goodE : ProperDim F.E (2 * m - 1)
  proj : ProjMap F.π
  into : ClosedImm F.into
  off : IsoOver F.π (outside F.z)
  blowup : F.Blowup
  pb : IsPullback F.exc F.base F.π F.z
  cut : Cut F.exc (-F.D.cls + Pic.pull F.π F.x.X.cls)

namespace Extension

variable {F} (R : F.Extension)

/-- Incidence splits along the graph and vertical pieces in top
dimension; degree data. -/
structure Geometry : Prop where
  goodI : ProperDim R.I (2 * m)
  goodV : ProperDim R.V (2 * m)
  proj : ProjMap R.π
  into : ClosedImm R.into
  off : IsoOver R.π (outside F.z)
  pb : IsPullback R.vert R.base R.π F.z
  split : Split R.graph R.vert (2 * m)
  cut : Cut R.exc (-Pic.pull R.vert (-R.D.cls + Pic.pull R.π F.x.X.cls))

end Extension
end Frame

/-- Geometry for §15. Activated by `geometryLaw`. -/
class GeometryLaw : Prop where
  graph {k : Type} [Field k] {U : Space k} {m : ℕ} {F : Frame m U} :
    F.Regular → F.Geometry
  incidence {k : Type} [Field k] {U : Space k} {m : ℕ} {F : Frame m U}
    (R : F.Extension) : F.Regular → R.Geometry

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
