module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Board
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Chop
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ActualArrays
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Frame

/-!
# Innovation estimates

*Arithmetic estimates* §12.2. Reuse of PeriodRelations Window (note including the prior
flag estimate and scan theorems, closely relevant). Here specifying
the results on the amplified completion and for arrays in the
sense of Lemma 12.1. Also covering actual sums irrespective of columns,
and limits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice Window

/-- DFT inverse columns, unitary scalar bounds both directions
(e.g. for use with literal mixing). -/
structure WaveTable (n : ℕ) : Prop where
  inv (j i : Fin n) :
    (dft n).conjTranspose j i = (sample j : ℂ) ^ i.val / (Real.sqrt n : ℂ)
  left : (dft n).conjTranspose * dft n = 1
  right : dft n * (dft n).conjTranspose = 1
  modulus (i j : Fin n) : ‖dft n i j‖ ≤ 1
  inv_modulus (j i : Fin n) : ‖(dft n).conjTranspose j i‖ ≤ 1

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]
variable {F : Pod ι} {c : Pitch F} {s : c.Stock}

namespace Board
variable (w : Board ι)

abbrev Belt (F : Pod ι) := F.safe w.all
abbrev Rack (F : Pod ι) := F.safe w.win

def turns (F : Pod ι) : Chop F (w.Belt F) (w.Belt F) :=
  .push (fun i => dft (w.N i)) (.refl _) fun _ => dft_mul_conjTranspose _

def cond (F : Pod ι) (p : Fin w.P) : Chop F (w.Belt F) (F.safe (aisle p w.m)) :=
  .pull (fun i => cut p (w.m i))
    ((belt_peer _ _).trans (aisle_peer _ _).symm)
    fun _ => cut_iso ..

def proj (F : Pod ι) (p : Fin w.P) : Chop F (F.safe (aisle p w.m)) (w.Rack F) :=
  .push (fun i => see p (w.m i)) (aisle_peer _ _) fun _ => see_epi ..

variable {X : Safe F.C.mood}

def modes (y : s.P (w.Belt F ◇ X)) := (w.turns F).act y
def probeAt (p : Fin w.P) (y : s.P (w.Belt F ◇ X)) :=
  (w.proj F p).act ((w.cond F p).act y)

def I (p : Fin w.P) (y : s.P (w.Belt F ◇ X)) := w.probeAt p (w.modes y)

/-- The property of direct arrays that we will use: decreasing
innovations. -/
def Mark (y : s.P (w.Belt F ◇ X)) : Prop := Antitone fun p => w.I p y

def factor (p : Fin w.P) : ℝ :=
  max (w.P / (w.P - (p.val : ℝ))) (w.P / (p.val + (1:ℝ)))

open Pitch.Stock

variable (s X)
structure Estimates (r : ℝ) : Prop where
  contraction (y z : s.P (w.Belt F ◇ X)) :
    (∑ p, (r * dist (w.I p y) (w.I p z))^2) / w.P ≤ (r * dist y z)^2
  all (p : Fin w.P) {y : s.P (w.Belt F ◇ X)} (hy : w.Mark y) (d) :
    (r * dist (w.I p y) d)^2 ≤ w.factor p * ((∑ q, (r * dist (w.I q y) d)^2) / w.P)
  mid {y : s.P (w.Belt F ◇ X)} (hy : w.Mark y) (d) :
    (r * dist (w.I w.mid y) d)^2 ≤ 2 * ((∑ q, (r * dist (w.I q y) d)^2) / w.P)
  mid_rms {y : s.P (w.Belt F ◇ X)} (hy : w.Mark y) (d) :
    r * dist (w.I w.mid y) d ≤ √2 * √((∑ q, (r * dist (w.I q y) d)^2) / w.P)

structure Laws : Prop where
  array {x} {y : s.P (w.Belt F ◇ X)} :
    Batch.Cheap F.W.toPace w.all → ArrayOf (w.Belt F) x y → w.Mark y
  raw_solo (a : Notes (w.Belt F) X) {y} :
    Models a.stack y → w.Mark (s.solo y)
  raw_bends (t : s.Tray) (a : Notes (w.Belt F) (X ◇ t.reg)) {y} :
    Models a.stack y → w.Mark (s.bends t y)
  closed : IsClosed {y : s.P (w.Belt F ◇ X) | w.Mark y}
  attach {r u : c.Stock} (h : Couple s r u)
      {Y : Safe F.C.mood} (y : s.P (w.Belt F ◇ X)) (z : r.P Y) :
    (∀ p, w.I p (h.attach y z) = h.attach (w.I p y) z) ∧
    (w.Mark y → w.Mark (h.attach y z))
  modes_solo (y : Hall F.C (w.Belt F ◇ X)) :
    ∃ z, w.modes (s.solo y) = s.solo z ∧
      z.toCell = run (X := Cell F.W) (dftGate w.N ⨷ (idG : X.post ⇝ _)) y.toCell
  probeAt_solo (p) (y : Hall F.C (w.Belt F ◇ X)) :
    ∃ z, w.probeAt p (s.solo y) = s.solo z ∧
      z.toCell = scan (m := w.m) (X := X.post) (W := F.W) p y.toCell
  modes_copies (d : s.P X) :
    w.modes (s.copies _ d) = s.copies _ d
  copies (p) (d : s.P X) :
    w.I p (s.copies _ d) = s.copies _ d
  call_sum (y z : s.P (w.Belt F ◇ X)) (t : ℝ) :
    (∑ p, call (w.I p y) (w.I p z) t) / w.P ≤ call y z t
  midpoint : Even w.P → w.factor w.mid = 2
  estimates (r : ℝ) : w.Estimates s X r

end Board

open Set MeasureTheory

structure WindowInequalities : Prop where
  waves (n : ℕ) : WaveTable n
  formulas {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι}
      {c : Pitch F} (s : c.Stock) (X : Safe F.C.mood) (x y : s.P X) :
    (∀ t, call x y t = vol (x ⊔ shift y (-t)) - vol x) ∧
    dist x y ^ 2 = 2 * ∫ t in Ioi 0, call x y t + call y x t
  laws {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι}
      {c : Pitch F} (s : c.Stock) (w : Board ι) (X : Safe F.C.mood) :
    w.Laws s X

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
