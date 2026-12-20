/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Canvas
public import OAI.NumberTheory.RankCircuits.Pool.Flags
public import OAI.NumberTheory.RankCircuits.Assembly.Nudge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable {z : Station} (k : Setup z) {I : Type}

/-- Slots with radii and activations. -/
structure Board (z : Station) (I : Type) where
  s : I → Slot
  d : I → ℝˢ
  p : I → ℝˢ

/-- Weather for the game:
cap scale `m`, movement scale `ε`, prox slope `lam`,
and a stabilizer `b` diverging slowly. -/
structure Weather (m : Scale) (ε lam b : ℝˢ) : Prop where
  scales : ⊥ < m ∧ m < k.g
  movement : 0 < ε ∧ ε ≺ 1 ∧ m.Mod ε⁻¹
  slope : 0 < lam ∧ lam ≼ 1 ∧ 1 ≼ lam
  slow : 0 < b ∧ 1 ≺ b ∧ b * ε ≺ 1

/-- Anchor slot. -/
structure Anchor (m : Scale) (a : Slot) : Prop where
  good : a.Good k.g
  thin : m.Tiny a.mu ∧ m.Tiny a.ell
  deep : m.Tiny a.nu⁻¹
  cheap : m.Tiny (k.tax a / a.nu)

namespace Board

variable (Q : Board z I)

@[trop_unfold] def α (i) := Q.p i / (2 * Q.d i)

def v [Fintype I] (ε : ℝˢ) := ∑ i, Q.p i * (Q.s i).mu / (2 * ε)
def h [Fintype I] (ε : ℝˢ) := ∑ i, Q.p i * (Q.s i).nu / (2 * ε)
def blemish (ε : ℝˢ) (i) := Q.p i * k.tax (Q.s i) / ε ^ 2
def j [Fintype I] (ε : ℝˢ) := ∑ i, Q.blemish k ε i

/-- Main geometry. -/
structure Fair (ε : ℝˢ) : Prop where
  freq (i) : (Q.s i).a ≼ 1 ∧ 1 ≼ (Q.s i).a
  broad (i) : 1 ≼ (Q.s i).ell
  thickness (i) : (Q.s i).t ≼ ε ∧ ε ≼ (Q.s i).t
  apart : Pairwise fun i j => (Q.s i).Apart (Q.s j)
  radius (i) : 0 < Q.d i ∧ Q.d i ≼ ε ∧ ε ≼ Q.d i
  active (i) : 0 < Q.p i ∧ Q.p i ≤ 1/4 ∧ 1 ≼ Q.p i

/-- Pool geometry. -/
def Clear (m : Scale) (a : Slot) : Prop :=
  ∀ i, m.Tiny (HitSide.lo.error a (Q.s i))

end Board


/-- Global prox objective. -/
def prox (lam : ℝˢ) (X Z : k.space.Flag) : ℝˢ :=
  (k.height Z).val + lam * (Z.nd X).val ^ 2 / 2

/-- Slot price, with ordinary metric. -/
def price (lam : ℝˢ) (s : Slot) (x F : (z.X s).Flag) : ℝˢ :=
  (k.energy s F).val + lam * (F.nd x).val ^ 2 / 2

def Prox (m : Scale) (ε lam : ℝˢ) (X Y : k.space.Flag) : Prop :=
  ∀ Z : k.space.Flag, Z.box (20 * m.v) → k.FixedFlag Z →
    prox k lam X Y ≤ₐ[m.v] prox k lam X Z + ε ^ 3

def AnchorRecovery (m : Scale) (ε : ℝˢ) (a : Slot) (x : (z.X a).Flag) (ξ : ℝˢ) : Prop :=
  ∃ F : (z.X a).Flag, F.box (2 * m.v) ∧
    (F.nd x).val ≤ₐ[m.v] ε ^ 3 ∧
    (k.hEnergy a F).val ≤ₐ[m.v] ξ + ε ^ 3

/-- Ticket for `τ`, a vertical cost allowance (in ε² units). -/
def AnchorPay (m : Scale) (ε lam τ : ℝˢ) (a : Slot) (xa ya : (z.X a).Flag) : Prop :=
  τ ≼ 1 ∧
  ∃ ξ η : ℝˢ, m.Mod ξ ∧ m.Mod η ∧
  (lam * (ξ - η) ≤ₐ[m.v] τ * ε ^ 2 + ε ^ 3) ∧
  AnchorRecovery k m ε a xa ξ ∧ AnchorRecovery k m ε a ya η ∧
  ∃ C : ℝˢ, 0 ≤ C ∧ C ≼ 1 ∧ ∀ F : (z.X a).Flag, F.box (20 * m.v) →
    η ≤ₐ[m.v] (k.hEnergy a F).val + C * ε ^ 2 * (F.nd ya).val + ε ^ 3

namespace Board

variable (Q : Board z I)

abbrev Flags := ∀ i, (z.X (Q.s i)).Flag

/-- Weighted score gain, divided by ε². -/
def score (ε lam : ℝˢ) (i : I) (x R T : (z.X (Q.s i)).Flag) : ℝˢ :=
  Q.α i * (Q.s i).mu * (price k lam (Q.s i) x R - price k lam (Q.s i) x T) / ε ^ 2

/-- Alignment of global, anchor and main readings. -/
structure Alignment (m : Scale) (a : Slot) (X : k.space.Flag) (xa : (z.X a).Flag)
    (x : Q.Flags) : Prop where
  box : X.box m.v
  anchorBox : xa.box m.v
  mainBox (i) : (x i).box m.v
  anchor : k.Portrait a X xa
  main (i) : k.Portrait (Q.s i) X (x i)
  height : m.Mod (k.height X).val
  cost (i) : m.Mod (k.energy (Q.s i) (x i)).val
  pool (i) : m.Tiny
    (((z.poolLow a (Q.s i)).map xa).nd₁ ((z.poolHigh a (Q.s i)).map (x i))).val

/-- Basic data, everything except anchor payment. -/
structure Valid (m : Scale) (ε lam b : ℝˢ) (a : Slot)
    (X Y : k.space.Flag) (xa ya : (z.X a).Flag) (x y : Q.Flags) : Prop where
  weather : Weather k m ε lam b
  anchor : Anchor k m a
  fair : Q.Fair ε
  clear : Q.Clear m a
  cross (i) : z.PoolCross a (Q.s i)
  first : Q.Alignment k m a X xa x
  second : Q.Alignment k m a Y ya y
  prox : Prox k m ε lam X Y

/-- Ideal displacement flags `L` (optional, to access rewards). -/
structure Ideal (ε : ℝˢ) (y L : Q.Flags) : Prop where
  nudge (i) : (L i).Nudged (y i) (Q.d i)
  mean (i) : (L i).ntr.val - (y i).ntr.val ≺ ε
  meanH (i) :
    (z.weave (Q.s i) (L i)).ntr.val - (z.weave (Q.s i) (y i)).ntr.val ≺ ε

/-- Horizontal normalized distances. -/
def hd (i) (X Y : (z.X (Q.s i)).Flag) : ℝˢ :=
  ((z.weave (Q.s i) X).nd (z.weave (Q.s i) Y)).val

def echoCost [Fintype I] (y L Z : Q.Flags) : ℝˢ :=
  ∑ i, Q.α i * (Q.s i).nu * ((Q.hd i (Z i) (L i)) ^ 2 - (Q.hd i (y i) (L i)) ^ 2) / 2

/-- Echo condition (to access sharp rewards). -/
structure Echo [Fintype I] (m : Scale) (ε lam b δ : ℝˢ)
    (X Y : k.space.Flag) (y L : Q.Flags) : Prop where
  gap : 0 ≤ δ ∧ δ ≼ 1
  bound (Z : k.space.Flag) (P : Q.Flags) {c : ℝˢ} (clean : k.CleanFlag c Z)
      (portraits : ∀ i, k.Portrait (Q.s i) Z (P i))
      (box : Z.box (20 * m.v)) (boxes : ∀ i, (P i).box (20 * m.v))
      (near : (Z.nd Y).val ≼ ε / b) :
    0 ≤ₐ[2] (prox k lam X Z - prox k lam X Y + Q.echoCost y L P
      + δ * ε * Q.h ε * (Z.nd Y).val) / (ε ^ 2 / b)

end Board

end OAI.NumberTheory.RankCircuits.SQ.Eng
