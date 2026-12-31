module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizontal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SpindleNozzle
public import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Arithmetic realizations of horizontals

We lift the slot to the clear category and give seats (`Nozzle`) on it.
Each seat specifies an orientation and two shift parameters. The degrees of
a tensor product of seats, even translated independently by motions,
must be among the designated horizontals.

* `Rack`: clear slot and amplifier functor.
* `Rig`: stage data on top of a rack; underlying stage in `Raw`.
* `Bench`: seats on a rack.
* `Dial`: seat commands with optional motion.
* `Ready`: arithmetic requirements for the rig, bench, and horizontals.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Spindle

variable {I : Type}
variable [Serre.Available.{0}]

structure Rack (N : Ac.{0}) [Tensor N] (U : UFrame I) (R : Arith) [R.NeutralTensor] where
  slot : Noise → Clear U R
  amp : TFun N (Clear U R)

variable {N : Ac.{0}} [Tensor N]
variable {U : UFrame I} {R : Arith} [R.NeutralTensor]

namespace Rack

variable (b : Rack N U R)

abbrev room (w : Ctx Noise) (E : N) :=
  w.eval b.slot ⊗ₒ b.amp E

def rawSlot (x : Noise) := amber U R (b.slot x)

def rawAmp := b.amp.seq (amber U R)

abbrev rawRoom (w : Ctx Noise) (E : N) :=
  w.eval b.rawSlot ⊗ₒ b.rawAmp E

def liftIso (w : Ctx Noise) :
    IsoA (amber U R (w.eval b.slot)) (w.eval b.rawSlot) :=
  Shape.rec
    (motive := fun s => (x : s.pos → Noise) →
      IsoA (amber U R (s.eval (b.slot ∘ x))) (s.eval (b.rawSlot ∘ x)))
    (fun _ => .refl _)
    (fun _ => .refl _)
    (fun _ _ l r x => (l (x ∘ Sum.inl)).tensor (r (x ∘ Sum.inr)))
    w.shape w.lab

def roomIso (w : Ctx Noise) (E : N) :
    IsoA (amber U R (b.room w E)) (b.rawRoom w E) :=
  (b.liftIso w).tensor (.refl (b.rawAmp E))

def IsClear {w : Ctx Noise} {E : N} (K : Sb (b.rawRoom w E)) : Prop :=
  ClearCut ((b.roomIso w E).inv.push K)

end Rack

structure Rig (M : ModeAlg) (b : Rack N U R) where
  pair : (x y : Noise) → Sb (b.rawSlot x ⊗ₒ b.rawSlot y)
  Regular : ∀ (w : Ctx Noise) (E : N), Sb (b.rawRoom w E) → Prop
  g : ∀ (w : Ctx Noise) (E : N), Sb (b.rawRoom w E) → M.Sq w.pos

variable {b : Rack N U R}
variable {M : ModeAlg}

def Rig.stage (r : Rig M b) : Stage M N (Raw U R) :=
  ⟨b.rawAmp, b.rawSlot, r.pair, r.Regular, r.g⟩

inductive Dial (M : ModeAlg) (I G : Type)
  | idle
  | test (p : Bool) (x : M.Mat) (c d : ℝ) (move : Option (I → TimeGroup G))

variable {G : Type} [Group G]

structure Bench (M : ModeAlg) (b : Rack N U R) (D : R.wires.SubRightAct (TimeGroup G)) where
  ampl : I → ℝ
  seat (noise : Noise) (p : Bool) (x : M.Mat) (c d : ℝ) : Nozzle D (b.slot noise)

variable {D : R.wires.SubRightAct (TimeGroup G)}

namespace Bench
variable (T : Bench M b D)

def play (x : Noise) : Dial M I G → Nozzle D (b.slot x)
  | .idle => .idle ..
  | .test p v c d none => T.seat x p v c d
  | .test p v c d (some z) => (T.seat x p v c d).move z

def run (w : Ctx Noise) (a : w.pos → Dial M I G) : Nozzle D (w.eval b.slot) :=
  Shape.rec
    (motive := fun s => (x : s.pos → Noise) → (s.pos → Dial M I G) →
      Nozzle D (s.eval (b.slot ∘ x)))
    (fun _ _ => .idle ..)
    (fun x q => T.play (x ()) (q ()))
    (fun _ _ l r x q =>
      (l (x ∘ Sum.inl) (q ∘ Sum.inl)).tensor (r (x ∘ Sum.inr) (q ∘ Sum.inr)))
    w.shape w.lab a

def batch (w : Ctx Noise) (E : N) (a : w.pos → Dial M I G) : Nozzle D (b.room w E) :=
  (T.run w a).tensor (.idle ..)

end Bench

namespace Dial

variable [TopologicalSpace G]
open Filter Topology

/-- Effect of each dial; here `π` gives the phase unitary. -/
def Reads (U : UFrame I) (π : TimeGroup G → M.Mat) : Dial M I G → M.Mat → Prop
  | .idle, v => v = 0
  | .test _ x c _ none, v => 0 < c ∧ v = x
  | .test _ x c _ (some z), v =>
    0 < c ∧ ∃ w, Tendsto z U.f (𝓝 w) ∧ v = Real.sqrt w.scale • (x * π w)

/-- Opposite placements. -/
inductive Opp : Dial M I G → Dial M I G → Prop
  | idle : Opp .idle .idle
  | test (p x c d c' d') : Opp (.test p x c d none) (.test (!p) x c' d' none)

end Dial

variable [U.CI] [TopologicalSpace G]

/-- A degree is the relaxation on this batch. -/
def Bench.Scores (T : Bench M b D) {w : Ctx Noise} {E : N} (a : w.pos → Dial M I G)
    (h : Degree (Sb (b.rawRoom w E))) : Prop :=
  ∀ K, h ((b.roomIso w E).hom.push K) = (T.batch w E a).d K

structure Ready {r : Rig M b} (π : TimeGroup G → M.Mat)
    (H : r.stage.Horizons) (T : Bench M b D) : Prop where
  shift (u p x c d i) : (T.seat u p x c d).c i = c * T.ampl i + d
  valid (u p x c d) : 0 < c → (T.seat u p x c d).Valid
  clear {w : Ctx Noise} {E K} : r.stage.Regular w E K → b.IsClear K
  here (w : Ctx Noise) (E) (a : w.pos → Dial M I G) (x : M.Probe w.pos) :
    (∀ i, (a i).Reads U π (x i)) →
    (T.batch w E a).Valid ∧ ∃ h : r.stage.Deg w E, T.Scores a h ∧ H.Here x h
  opp (w : Ctx Noise) (E) (a a' : w.pos → Dial M I G) (x : M.Probe w.pos) :
    (∀ i, (a i).Reads U π (x i)) → (∀ i, (a' i).Reads U π (x i)) →
    (∀ i, (a i).Opp (a' i)) →
    ∀ h k : r.stage.Deg w E, T.Scores a h → T.Scores a' k →
      r.stage.Prefix b.IsClear h k

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

