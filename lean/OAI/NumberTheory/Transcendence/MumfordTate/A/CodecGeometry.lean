module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecFormat
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Rep
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Frames
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiBasis
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# External codes for Cells and bases

These describe the geometry inputs in purely eager terms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open AlgebraicGeometry CategoryTheory

namespace Format

section Geometry

variable {R ι : Type} [CommRing R] (cf : R → Format)

def clause (l : Label ι) (c : PP.Clause R ι) : Format :=
  .nat c.1 ∧ₙ .list (.poly (l.sum (.fin c.1)) cf) c.2

/-- Coherent formula on points with values in local rings. -/
def pp (l : Label ι) (p : PP.Pred R ι) : Format :=
  provide fun e => require (PP.Codes e p) (.list (.clause cf l) e)

variable {X Y : SchFT R} [AGFrame X] [AGFrame Y]
open AGFrame

/-- Graph on names (source then target). -/
def morphism (f : X ⟶ Y) : Format :=
  .pp cf (.sum (.fin (arity X)) (.fin (arity Y))) (graph f)

/-- Arity and kernel of the naming relation. -/
def scheme (X : SchFT R) [AGFrame X] : Format :=
  .nat (arity X) ∧ₙ .morphism cf (𝟙 X)

/-- Graph on names + one variable for the value. -/
def regular (f : Γ(X.X, ⊤)) : Format :=
  .pp cf (.sum (.fin (arity X)) .unit) (regGraph X ⊤ (X.X.rawOf ⊤ f))

end Geometry

/-- As a list of (index, coefficient), repeats allowed. -/
def sparse {R ι : Type*} [AddCommMonoid R] (index : ι → Format) (cf : R → Format)
    (v : ι →₀ R) : Format :=
  provide fun xs => require (sparseSum xs = v) (.list (.pairs index cf) xs)

def free {ι : Type*} (index : ι → Format) (v : FreeAbelianGroup ι) : Format :=
  .sparse index .int (FreeAbelianGroup.toFinsupp v)

section Cell

variable {R : Type} [CommRing R] (cf : R → Format)
  {A B : Cell (SchFT R)} [∀ i, AGFrame (A.X i)] [∀ i, AGFrame (B.X i)]

/-- Row indexed by source, column by target. -/
def arrows (l : Label A.ι) (m : Label B.ι) (d : (i : A.ι) → (j : B.ι) →
    FreeAbelianGroup (A.X i ⟶ B.X j)) : Format :=
  table l fun i => table m fun j => .free (.morphism cf) (d i j)

def map (l : Label A.ι) (m : Label B.ι) (f : A ⟶ B) : Format :=
  .arrows cf l m f.f

/-- Size; scheme frames; degrees; differential. -/
def cell (l : Label A.ι) : Format :=
  .nat l.n ∧ₙ (table l fun i => .scheme cf (A.X i)) ∧ₙ
  .vec l .int A.deg ∧ₙ .arrows cf l l A.d

end Cell

/-- A semialgebraic formula. List of clauses, each clause a list of signed
integer polynomials: true for > 0, false for ≤ 0. -/
def dnf {V : Type} (l : Label V) : DNF V → Format :=
  .list (.list (.pairs (.poly l .int) .bool))

section Betti

open BasisFormat AGFrame Betti

variable {R : Type} [CommRing R] {s : (Sp R).pt ℂ}
  {A : Cell (SchFT R)} [∀ i, AGFrame (A.X i)] {n : ℤ}

def simplexLabel (q : ℕ) (X : SchFT R) [AGFrame X] : Label (FormulaVar q X) :=
  .sum (.sigma (.fin (q+1)) .unit) (.sigma (.fin (arity X)) (.sum .unit .unit))

/-- Formula for graph on names of a singular simplex.
Variables simplex coordinates, then name coordinates alternating re im. -/
def singular {X : SchFT R} [AGFrame X] {q : ℕ} (σ : C(simplex q, X.pt s)) : Format :=
  provide fun p => require (∀ t a, DNF.eval p (coords t a) ↔ names a (σ t).val)
    (.dnf (simplexLabel q X) p)

def atom (l : Label A.ι) (g : (frame A s).gen n) : Format :=
  l.index g.i ∧ₙ .nat g.q ∧ₙ .singular (X := A.X g.i) (s := s) g.s

/-- A dual cycle giving a coordinate. -/
def coordinate (l : Label A.ι) (f : A.HB s ℚ n →ₗ[ℚ] ℚ) : Format :=
  provide fun c => require ((frame A s).IsCycle c ∧ functional c = f)
    (.sparse (.atom l) .rat c)

end Betti

open Geo Opposite
variable {K : Type} [Field K] (cf : K → Format)
  {A : Cell (SchFT K)} [∀ i, AGFrame (A.X i)] {n : ℤ}

/-- List of summands a db₁ ... dbᵣ. -/
def form {X : SchFT K} [AGFrame X] (x : ((NΓ K).obj (op X)).E n) : Format :=
  provide fun l => require (DWords.Deg l n ∧ NForms.eval X l = NForms.value X x)
    (.list (.pairs (.regular cf (X := X)) (.list (.regular cf (X := X)))) l)

/-- Predicate on a smooth affine cocycle presentation. -/
def Roof (x : A.HD n) {B : Cell (SchFT K)} (f : B ⟶ A) (z : (B.coh (NΓ K)).E n) : Prop :=
  (∀ i, Smooth (B.X i).π) ∧
  (∀ i, IsAffine (B.X i).X) ∧
  Function.Bijective (Cell.pullD n f) ∧
  (B.coh (NΓ K)).Cycle z ∧
  Cell.pullD n f x = B.fromForms n ((B.coh (NΓ K)).cl z)

/-- One de Rham class: Cell through which to compute it, map, cocycle
(one form per vertex). -/
def dR (l : Label A.ι) (x : A.HD n) : Format :=
  provide fun B : Cell (SchFT K) =>
  provide fun m : Label B.ι =>
  provide fun [∀ i, AGFrame (B.X i)] =>
  provide fun f : B ⟶ A =>
  provide fun z => require (Roof x f z)
    (.cell cf m ∧ₙ .map cf m l f ∧ₙ table m fun i => .form cf (z.val i (n - B.deg i)))

/-- Betti basis via dual cycles; de Rham basis by cocycles. -/
def bases {s : K →+* ℂ} {ι : Type} (l : Label A.ι) (k : Label ι)
    (r : A.Frames s n ι) : Format :=
  (table k fun i => .coordinate l (r.b.coord i)) ∧ₙ table k fun i => .dR cf l (r.d i)

end Format

/-- Bundle a Cell with display data and degree. -/
structure Object (K : Type) [Field K] where
  cell : Cell (SchFT K)
  label : Label cell.ι
  [display : ∀ i, AGFrame (cell.X i)]
  degree : ℤ

attribute [instance] Object.display

section

variable {K : Type} [Field K] [Algebra K ℂ]

abbrev Object.Frames (A : Object K) (ι : Type) :=
  A.cell.Frames (algebraMap K ℂ) A.degree ι

def Format.object (cf : K → Format) (A : Object K) : Format :=
  .cell cf A.label ∧ₙ .int A.degree

def Format.findBases (cf : K → Format) (A : Object K) : Format :=
  provide fun n => .nat n ∧ₙ provide fun b : A.Frames (Fin n) => .bases cf A.label (.fin n) b

end

/-- All Cells admit display data; Cells and bases always admit codes.
No effectiveness premises. -/
structure Displayable (K : Type) [Field K] [Algebra K ℂ] (cf : K → Format) : Prop where
  exists_display (A : Cell (SchFT K)) :
    Nonempty (Label A.ι) ∧ Nonempty (∀ i, AGFrame (A.X i))
  object (A : Object K) : (Format.object cf A).Admits
  bases (A : Object K) {ι : Type} (l : Label ι) (b : A.Frames ι) :
    (Format.bases cf A.label l b).Admits

structure NFObject where
  K : IntermediateField ℚ ℂ
  [nf : NumberField K]
  obj : Object K

attribute [instance] NFObject.nf

/-- Coverage and algorithms for constructing bases. -/
structure Geometry : Prop where
  rat : Displayable ℚ .rat
  field (K : IntermediateField ℚ ℂ) [NumberField K] :
    (Format.field K).Admits ∧ Displayable K .coeff
  bases_rat : Algorithm (.object .rat) (.findBases .rat)
  bases : Algorithm (fun x : NFObject => .field x.K ∧ₙ .object .coeff x.obj)
    (fun x => .findBases .coeff x.obj)

end OAI.NumberTheory.Transcendence.Effective.Codec
