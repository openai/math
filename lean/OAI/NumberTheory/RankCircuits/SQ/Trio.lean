/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Net
public import OAI.NumberTheory.RankCircuits.Pool.Flags

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

variable {z : Station}

namespace Setup

/-- Three cards: one high, two low (possibly identical).
All parameters fixed while varying target flags. -/
structure Trio (k : Setup z) where
  H : Slot
  L : Bool → Slot
  A : ℝˢ
  κ : ℝˢ
  αH : ℝˢ
  αL : Bool → ℝˢ
  goodH : H.Good k.g
  goodL (i) : (L i).Good k.g
  cross (i) : z.PoolCross (L i) H
  cap : k.Live A
  one : 1 ≤ A
  tilt : k.Live κ
  coefH : k.Live αH
  coefL (i) : k.Live (αL i)
  activeH : 40*A*αH ≤ 1/4
  activeL (i) : 8*A*αL i ≤ 1/4

namespace Trio

variable {k : Setup z} (q : k.Trio)

def pH := 40*q.A*q.αH
def pL (i) := 8*q.A*q.αL i

theorem mod_A : z.G.Mod q.A := by trop only [q.cap]
abbrev grid := k.mesh q.A q.mod_A

def both (f : Bool → ℝˢ) := f false + f true

/-- Regularity coefficient for output. -/
def C := 100*q.A*q.κ + 2*(q.pH*q.H.nu + both fun i => q.pL i * (q.L i).nu)

/-- RHS allowances in Euler inequality. -/
def error :=
  q.pH * (k.tax q.H + q.κ * q.A * q.H.mu) +
  (both fun i => q.pL i * (k.tax (q.L i) + q.κ * q.A * (q.L i).mu)) +
  q.pH * q.H.mu * (both fun i => q.pL i * (q.L i).nu * HitSide.lo.error (q.L i) q.H) +
  q.pH * q.H.mu * q.pH * q.H.nu +
  (both fun i => q.pL i * (q.L i).mu) * (q.pH*q.H.nu + both fun i => q.pL i * (q.L i).nu)

abbrev High := (z.X q.H).Flag
abbrev Low (i) := (z.X (q.L i)).Flag

/-- Squared distance in the pool between low i and high. -/
def through (i) (L : q.Low i) (H : q.High) : ℝˢ :=
  (((z.poolLow (q.L i) q.H).map L).nd ((z.poolHigh (q.L i) q.H).map H)).val ^ 2

/-- Objective for global flag `Z` with representatives `RH, RL`. -/
def objective (TH : q.High) (TL : ∀ i, q.Low i)
    (Z : k.space.Flag) (RH : q.High) (RL : ∀ i, q.Low i) : ℝˢ :=
  (k.height Z).val + q.κ * Z.nnorm.val ^ 2 / 2 +
  q.αH * q.H.nu * ((z.weave q.H RH).nd (z.weave q.H TH)).val ^ 2 / 2 +
  (both fun i => q.αL i * (q.L i).nu *
    ((z.weave (q.L i) (RL i)).nd (z.weave (q.L i) (TL i))).val ^ 2 / 2)

/-- Good target on a single card. Paid on all cuts. -/
structure Target (s : Slot) (T : (z.X s).Flag) : Prop where
  grid : T.On q.grid
  paid : k.PaidFlag s T

/-- Capped global flag and capped representatives, admissible as
competitor for objective. -/
structure Team (Z : k.space.Flag) (RH : q.High) (RL : ∀ i, q.Low i) : Prop where
  box : Z.box q.A
  boxH : RH.box q.A
  boxL (i) : (RL i).box q.A
  portraitH : k.Portrait q.H Z RH
  portraitL (i) : k.Portrait (q.L i) Z (RL i)

/-- Sweep guarantees. -/
structure Response (TH : q.High) (TL : ∀ i, q.Low i)
    (Z : k.space.Flag) (RH : q.High) (RL : ∀ i, q.Low i) : Prop extends q.Team Z RH RL where
  grid : Z.On q.grid
  gridH : RH.On q.grid
  gridL (i) : (RL i).On q.grid
  clean : k.CleanFlag q.C Z
  optimal (P YH YL) (team : q.Team P YH YL) (x : z.G.R) (lo : 0 ≤ x) (hi : x ≤ 1) :
    q.objective TH TL Z RH RL + q.κ * x.val * (P.nowe Z (-x)).val
      ≤ₐ[k.g.v] q.objective TH TL P YH YL
  euler : ∃ c : ℝˢ, 0 ≤ c ∧ c ≼ 1 ∧
    q.κ * (k.deficit Z).val +
    q.αH * (((k.body q.H 0).dg TH).val - ((k.body q.H 0).dg RH).val) +
    (both fun i =>
      q.αL i * (((k.body (q.L i) 0).dg (TL i)).val - ((k.body (q.L i) 0).dg (RL i)).val) +
      q.αH * q.αL i * q.H.mu * (q.L i).nu *
        (q.through i (RL i) TH - q.through i (TL i) TH + ((RL i).nd (TL i)).val ^ 2) / 2)
    ≤ₐ[k.g.v] c * q.error

end Trio
end Setup

/-- VF sweep seam. -/
class VFSweep : Prop where
  sweep {z : Station} {k : Setup z} (q : k.Trio) {I : NSA.Obj.{0}} [Testable I]
      (TH : I → q.High) (TL : I → ∀ i, q.Low i)
      (lh : Legal TH) (ll : ∀ i, Legal (fun j => TL j i)) :
    ∃ (Z : I → k.space.Flag) (RH : I → q.High) (RL : I → ∀ i, q.Low i),
      Legal Z ∧ Legal RH ∧ (∀ i, Legal (fun j => RL j i)) ∧
      ∀ j, q.Target q.H (TH j) → (∀ i, q.Target (q.L i) (TL j i)) →
        q.Response (TH j) (TL j) (Z j) (RH j) (RL j)

end OAI.NumberTheory.RankCircuits.SQ
