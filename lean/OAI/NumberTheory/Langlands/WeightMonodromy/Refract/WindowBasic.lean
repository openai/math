module

public import OAI.NumberTheory.Langlands.EN.Socket.Scan
public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Readings in finite windows and common lemmas needed. Distance/Matrix discharge the laws. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open EN
open scoped Ac
set_option autoImplicit false

variable [Env] {G : Geo finiteKit} [Control G] [Split G]
local notation "S" => G.socket
local notation "C" => G.socket.cell

open MeasureTheory

section
variable {T U : Type} [Finite T] [AddCommGroup T] [Finite U] [AddCommGroup U]
variable (f : Mor (G.socket.cell T) (G.socket.cell U))

/-- Range subobject at h. -/
def ray (h : ℝ) := (((S).W.eval h).map f).range

/-- Range, as an emitter. -/
def beam (h : ℝ) := (S).scan h U (ray f h)

/-- Range length. -/
def mass (h : ℝ) := (len (S).W.D).rk (((S).W.eval h).map f)

def area (η : ℝ) := 2 * ∫ h in 0..η, mass f h

def LinearMass (η a : ℝ) : Prop :=
  ∀ h ∈ Set.Icc 0 η, mass f h = h * a

end

variable (G) in
/-- Distance formula (and mass inequalities) for horizontal ranges. For a binary
reading selecting full outputs, `a` is output count times rate per output. -/
structure DistanceLaw : Prop where
  integrable {T U : Type} [Finite T] [AddCommGroup T] [Finite U] [AddCommGroup U]
    (f : Mor (C T) (C U)) {η} : 0 < η → IntervalIntegrable (mass f) volume 0 η
  super {T U : Type} [Finite T] [AddCommGroup T] [Finite U] [AddCommGroup U]
    (f : Mor (C T) (C U)) {h k : ℝ} : 0 ≤ h → 0 ≤ k → mass f h + mass f k ≤ mass f (h + k)
  square {T U V W : Type} [Finite T] [AddCommGroup T] [Finite U] [AddCommGroup U]
    [Finite V] [AddCommGroup V] [Finite W] [AddCommGroup W]
    {f : Mor (C T) (C W)} {g : Mor (C U) (C W)} (k : Mor (C V) (C W))
    {η a b} : 0 < η → LinearMass f η a → LinearMass g η b →
      (∀ h ∈ Set.Icc 0 η, ray k h = ray f h ⊔ ray g h) →
      dist (beam f η) (beam g η) ^ 2 = 2 * area k η - η ^ 2 * (a + b)
  norm {T U : Type} [Finite T] [AddCommGroup T] [Finite U] [AddCommGroup U]
    {f : Mor (C T) (C U)} {η a} : 0 < η → LinearMass f η a →
      dist (beam f η) 0 ^ 2 = η ^ 2 * a

variable {R T : Type} [Finite T] [AddCommGroup T]
variable (v : R → Mor (G.socket.cell T) (G.socket.cell T))

/-- The horizontal pull arrow for a matrix over the acting ring.
First tag each output; last include each input. Arrows dual to label maps. -/
def tray {m k : Type} [Fintype m] [Fintype k] [DecidableEq m]
    (F : Matrix m k R) : Mor (C (m → T)) (C (k → T)) :=
  ∑ i, ∑ j, (S).castMap (AddMonoidHom.single (fun _ => T) i) ≫ₐ
    v (F i j) ≫ₐ (S).castMap (Pi.evalAddMonoidHom (fun _ => T) j)

variable [CommRing R]

/-- Evaluated at this temperature, the arrows define a ring action. -/
def ActFits (h : ℝ) : Prop :=
  ∃ r : R →+* Mor ((S).W.eval h (C T)) ((S).W.eval h (C T)),
    ∀ x, ((S).W.eval h).map (v x) = r x

open Matrix

structure TrayLaw (h : ℝ) : Prop where
  product {m k n : Type} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    (F : Matrix m k R) (H : Matrix k n R) :
      mass (tray v (F * H)) h ≤ mass (tray v F) h ∧
      mass (tray v (F * H)) h ≤ mass (tray v H) h
  block {m k n l : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l]
    (F : Matrix m k R) (H : Matrix n l R) :
      mass (tray v (fromBlocks F 0 0 H)) h = mass (tray v F) h + mass (tray v H) h
  stack {m k n : Type} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    (F : Matrix m k R) (H : Matrix n k R) :
      ray (tray v (fromRows F H)) h = ray (tray v F) h ⊔ ray (tray v H) h
  full {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (F : Matrix m k R) : Full F →
      mass (tray v F) h = max 0 h * (Fintype.card m * EN.rate G (.ofFinite T))
  single (x : R) :
    mass (tray v (x • (1 : Matrix Unit Unit R))) h = mass (v x) h

variable (G) in
def MatrixLaw : Prop :=
  ∀ {R T : Type} [CommRing R] [Finite T] [AddCommGroup T]
    {v : R → Mor (C T) (C T)} {h}, ActFits v h → TrayLaw v h

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
