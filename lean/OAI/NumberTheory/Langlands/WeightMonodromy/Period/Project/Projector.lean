module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pens
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Spools
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint.PaintAnalytic
public import OAI.ArithmeticGeometry.Langlands.Adic.SharpClose
public import OAI.NumberTheory.Langlands.Tilt.Kummer

/-!
# Coloring by tilt maps

Piece of the portal construction: solve either sheet independently.
A projector encodes paint formulae and their evaluation laws as
functions of a tilt map (glint) alone. This API separates arena
and cutting-scale considerations.

The two tests are:

* admissibility: map is isometric up to scaling restored by Frobenius,
  width shift likewise. Used for target evaluation.
* modeling the given Galois element up to Frobenius and sharp
  precision. Used for source evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace Project

open ArithmeticGeometry.Langlands

open Matrix

variable (r : Run)

local notation "C♭" => Tilt r.P.p (Cp r.P.p)

@[ext] structure Glint where
  y : C♭ →+* C♭
  int (a : C♭) : ‖a‖ ≤ 1 → ‖y a‖ ≤ 1

def self : Glint r := ⟨RingHom.id _, fun _ h => h⟩

namespace Glint

variable {r}

def twist (g : Glint r) (j : ℕ) : C♭ →+* C♭ :=
  (iterateFrobenius C♭ r.P.p (r.P.f * j)).comp g.y

lemma twist_apply (g : Glint r) (j : ℕ) (a) :
    g.twist j a = g.y a ^ r.P.p ^ (r.P.f * j) := rfl

def Clear (g : Glint r) (j : ℕ) : Prop := ∀ a, ‖g.twist j a‖ = ‖a‖

end Glint

abbrev Family := ℕ → Glint r

def still : Family r := fun _ => self r

abbrev Sq (b : Bool) := BoxMat r.P.d (Paint r.P.p (r.P.sheet b))

variable {r}

def packet {b : Bool} (x : ℕ → Sq r b) : r.Pigment b :=
  Matrix.of fun a h i => x i a h

/-- Width admits transport by this family with small residual width loss. -/
def Admits (y : Family r) (w : Window) : Prop :=
  ∃ k : ℕ → ℕ, ∀ i, (y i).Clear (k i) ∧
    r.P.Q ^ k i ≤ r.win w i ∧ r.win w i ≤ (r.dial i).cap * r.P.Q ^ k i

structure Models (y : Family r) (j : ℕ → ℕ) (s : r.Sail) : Prop where
  sails : r.Sails s j
  clear (i) : (y i).Clear (j i)
  close (i) : Adic.SharpClose ((y i).twist (j i)) (r.P.base.galMap (s i)) (r.dial i).depth

variable (r) in
structure Single (b : Bool) where
  U : Family r → r.Pigment b
  band (i j : ℕ) (g : Glint r) : Sq r b

def MakesAnalytic {b} (f : Glint r → Sq r b) : Prop :=
  ∀ {S : Set (Cp r.P.p)} (T : Tower (Cp r.P.p) S) (g : T.X → Glint r)
    (_ : ∀ a, T.TiltFn (fun x => (g x).y a)) (d e),
    Paint.Analytic T (fun x => f (g x) d e)

namespace Single

variable {b : Bool} (p : Single r b)

def bands (j : ℕ → ℕ) (y : Family r) : r.Pigment b :=
  packet fun i => p.band i (j i) (y i)

structure Valid : Prop where
  analytic (i j) : MakesAnalytic (p.band i j)
  unit {y w} (h : Admits y w) : r.UnitAt w (p.U y)
  source (w) {y j s} (h : Models y j s) :
    r.EqAt w (p.bands j y) (proj (r.P.sheet b).co * p.U (still r) * r.sailDye b s)
  target (j) {y w} (h : Admits y w) :
    r.EqAt w (p.bands j y)
      (r.coeffDye b (fun i => (r.P.sheet b).power (j i)) * p.U y)

end Single

variable (r) in
def Aligns (z : C♭) (s : AbsGal r.P.L) (u h : ℕ) : Prop :=
  (r.P.p : ℤ_[r.P.p]) ^ h ∣ u - Tilt.kummer z (r.P.base.galMap s)

variable (r) in
structure Multi (b : Bool) where
  W : Family r → r.Pigment b
  color (k : r.C.Tags) (i : ℕ) (g : Glint r) : Sq r b

namespace Multi

variable {b : Bool} (m : Multi r b)

def hue (k : r.C.Tags) (y : Family r) : r.Pigment b :=
  packet fun i => m.color k i (y i)

structure Valid (z : C♭) (p : Single r b) : Prop where
  analytic (k i) : MakesAnalytic (m.color k i)
  high (k y) (hk : k ≠ 0) : proj (r.P.sheet b).co * m.hue k y = 0
  one (y) : m.hue 1 y = r.coeffDye b (fun _ => (r.P.sheet b).N) * m.W y
  unit {y} (h : Admits y .second) : r.UnitAt .second (m.W y)
  source (w) {y s} (h : Models y (fun _ => 0) s) (u : ℕ → ℕ)
      (hu : ∀ i, Aligns r z (s i) (u i) (r.height i b)) :
    r.EqAt w (∑ k : r.C.Tags, ((fun i => u i : r.Dye b) ^ k.val) • m.hue k y)
      (p.U (still r) * r.sailDye b s)

end Multi

variable (r)

structure Projector where
  p : ∀ b, Single r b
  m : Multi r false

variable {r} in
structure Projector.Valid (t : Projector r) (z : C♭) : Prop where
  single (b) : (t.p b).Valid
  multi : t.m.Valid z (t.p false)

/-- Evaluation solution for every beacon parameter. -/
def Projects : Prop :=
  ∀ z : C♭, Depth r.P.p z (1 / r.P.ram) →
    (∀ i, r.P.base.galMap i • z.sharp = z.sharp) →
      ∃ t : Projector r, t.Valid z

end Project

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
