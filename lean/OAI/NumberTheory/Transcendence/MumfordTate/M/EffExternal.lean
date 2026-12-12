module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.ExternalSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecPresentation
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSystemSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactActual

/-!
# External measurement algorithm, thm:M
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.External

open AlgebraicGeometry CategoryTheory Matrix
open Effective Codec Deep Groups Measurement Cell Trellis
open J.External (procedure)

local notation "cc" => algebraMap ℚ ℂ

variable (pp : PP)

/-! ### Encoding measurements -/

/-- Ascending coefficients through natDegree. -/
def base (B : L.Base) : Format :=
  .vec (.fin (B.line.d.natDegree + 1)) .rat (fun i => B.line.d.coeff i) ∧ₙ .rat B.a

/-- Formula describing graph of real path-coordinate:
variables in order time in [0,1], value. -/
def graph (f : unitInterval → ℝ) : Format :=
  provide fun p => require (∀ t : unitInterval × ℝ,
      DNF.eval p (Sum.elim (fun _ => (t.1 : ℝ)) (fun _ => t.2)) ↔ f t.1 = t.2)
    (.dnf (.sum .unit .unit) p)

/-- A representative loop with real and imaginary parts. -/
def loop {B : L.Base} (γ : B.Loop) : Format :=
  provide fun p : Path B.anchor B.anchor => require (Path.Homotopic.Quotient.mk p = γ)
    (table (.sum .unit .unit) fun j =>
      graph fun t => Sum.elim (fun _ => (p t).val.re) (fun _ => (p t).val.im) j)

section Labels

variable {n F I : Type} [DecidableEq n] [Fintype n]
  [DecidableEq F] [Fintype F]
  (k : Label n) (f : Label F) (i : Label I)
  {B : L.Base}

def basis (b : GL n ℚ) : Format :=
  .matrix k k .rat b.val ∧ₙ .matrix k k .rat b.inv

/-- Algorithm giving monodromy on loops; quotient basis; readers; writers and twists. -/
def front (M : Front B n F I) : Format :=
  procedure loop (fun γ => .matrix (f.sum k) (f.sum k) .int (M.mon γ)) ∧ₙ
  basis k M.basis ∧ₙ
  .vec i (.vec (f.sum k) .int) M.read ∧ₙ
  .vec i (.vec f .rat) M.write ∧ₙ .vec i .nat M.twist

def paths (M : Front B n F I) : Format :=
  provide fun l : List (I × B.Loop) =>
    require (Submodule.span ℚ (M.readMove '' {p | p ∈ l}) = ⊤ ∧
      Submodule.span ℂ (M.writeMove '' {p | p ∈ l}) = ⊤)
      (.list (.pairs i.index loop) l)

def subbasis {m : Type} [DecidableEq m] [Fintype m] (l : Label m) (Z : Subbasis m n) : Format :=
  basis l Z.basis ∧ₙ .matrix k l .int Z.push ∧ₙ .matrix l k .int Z.left

def actual [EtaleAnFacts] (V : Sys ⊥ n) : Format :=
  provide fun B => provide fun F : Idx => provide fun I : Idx =>
    provide fun R : Ribbon B n F I => require (∃ H, Actual pp V R H)
      (base B ∧ₙ .nat F.label.n ∧ₙ .nat I.label.n ∧ₙ front k F.label I.label R.toFront)

end Labels

/-- Present primitive subcohomology using a closed immersion.
Target projective space in some frame (no coordinates needed).
Bases for the cohomology and Betti inclusion matrix. -/
def primitive {n : Idx} (X : Sys ⊥ n) : Format :=
  provide fun A : SchFT ℚ =>
  provide fun [frame : AGFrame A] =>
  provide fun ι : Idx =>
  provide fun [AGFrame (PSpace.rel ι (Sp ℚ))] =>
  provide fun e : A ⟶ PSpace.rel ι (Sp ℚ) =>
  provide fun d : ℕ =>
  provide fun m : Idx =>
  provide fun r : (single A).Frames cc d m =>
  provide fun t => provide fun f =>
  letI : ∀ i : (single A).ι, AGFrame ((single A).X i) := fun _ => frame
  require (Smooth A.π ∧ IsClosedImmersion e.hom ∧
    (∀ x, A.π.rdim x = d) ∧ PrimitiveMap pp X e d r t f)
    (.scheme .rat A ∧ₙ .nat ι.label.n ∧ₙ .scheme .rat (PSpace.rel ι (Sp ℚ)) ∧ₙ
      .morphism .rat e ∧ₙ .nat d ∧ₙ .nat m.label.n ∧ₙ .bases .rat .unit m.label r ∧ₙ
      .int t ∧ₙ .matrix m.label n.label .rat f)

section

variable [EtaleAnFacts] {n : Idx}

/-- A mixed measurement: measured space (expression, frames), actual front, quotient. -/
def mixedOutput (Y : Sys ⊥ n) : Format :=
  provide fun m : Idx =>
  provide fun V : Sys ⊥ m =>
  provide fun q => require (QuotientMap V Y q)
    (presentation pp m.label V ∧ₙ actual pp m.label V ∧ₙ .matrix n.label m.label .rat q)

/-- Parts of a pure measured sum.
At each part: expression with frames; primitive presentation;
and index list locating its basis in total numbering. -/
def parts {l : Idx} {m : l → Idx} (k : Label (Σ i, (m i).α))
    (V : ∀ i, Sys ⊥ (m i)) : Format :=
  table l.label fun i => presentation pp (m i).label (V i) ∧ₙ
    primitive pp (V i) ∧ₙ table (m i).label fun j => k.index ⟨i,j⟩

/-- Pure measurement: parts, actual front, projection and section. -/
def pureOutput (Y : Sys ⊥ n) : Format :=
  provide fun l : Idx =>
  provide fun m : l → Idx =>
  provide fun k =>
  provide fun V : ∀ i, Sys ⊥ (m i) =>
  provide fun q =>
  provide fun j => require ((∀ i, Geometric pp ⊥ (V i)) ∧
    (∀ i, TwistedPrimitive pp (V i)) ∧ SplitMaps (RSys.iSum V) Y q j)
    (parts pp k V ∧ₙ actual pp k (RSys.iSum V) ∧ₙ
      .matrix n.label k .rat q ∧ₙ .matrix k n.label .rat j)

end

/-! ### Algorithms -/

/-- Input = presentation (expression and frames). -/
structure Input where
  n : Idx
  X : Sys ⊥ n

def input (x : Input) : Format := presentation pp x.n.label x.X

/-- Threshold and algorithm on twists. -/
def high (output : ℤ → Format) : Format :=
  provide fun N => .int N ∧ₙ procedure (fun a => require (N ≤ a) (.int a)) output

structure Request where
  B : L.Base
  n : Idx
  F : Idx
  I : Idx
  value : Front B n F I

def Request.data (r : Request) : Format :=
  base r.B ∧ₙ .nat r.n.label.n ∧ₙ .nat r.F.label.n ∧ₙ .nat r.I.label.n ∧ₙ
  front r.n.label r.F.label r.I.label r.value

structure Restrict extends Request where
  m : Idx
  b : Matrix n m ℚ
  inj : Function.Injective (b.map cc).mulVec

def Restrict.input (r : Restrict) : Format :=
  r.toRequest.data ∧ₙ .nat r.m.label.n ∧ₙ .matrix r.n.label r.m.label .rat r.b

def Restrict.output (r : Restrict) : Format :=
  provide fun Z => require (Subbasis.Fits Z r.b r.value.basis)
    (subbasis r.n.label r.m.label Z ∧ₙ
      front r.m.label r.F.label r.I.label (r.value.limitQuotient Z))

structure Result [EtaleAnFacts] : Prop where
  input_iff (x : Input) : (input pp x).Admits ↔ Geometric pp ⊥ x.X
  mixed : Codec.Algorithm (input pp) (fun x => high fun a =>
    mixedOutput pp (x.X.tateTwist tateSys a))
  pure_case : Codec.Algorithm (fun x => require (PurePart pp x.X) (input pp x))
    (fun x => high fun a => pureOutput pp (x.X.tateTwist tateSys a))
  loops (B : L.Base) (γ : B.Loop) : (loop γ).Admits
  restrict : Codec.Algorithm Restrict.input Restrict.output
  witnesses : Codec.Algorithm (fun r : Request => require r.value.Spans r.data)
    (fun r => paths r.I.label r.value)

/-- External algorithm for thm:M. -/
def Theorem : Prop :=
  ∃ _ : EtaleAnFacts, Result comparisonPP

end OAI.NumberTheory.Transcendence.MumfordTate.M.External
