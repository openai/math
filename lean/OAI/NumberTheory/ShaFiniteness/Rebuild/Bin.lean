module

public import OAI.NumberTheory.ShaFiniteness.FS.Tie

/-!
# Bins for reconstruction

A bin is cut out by a pair of optimizers. It contributes an approximate
basic square. The mesh `δ` controls its vertical error; smaller bins arise
by subdivision (without changing total mass). We don't require positive
mass for an individual bin.

To obtain operator actions, we also require compatibility of history
and endpoints with spectators and surviving gates. Spectator invariance
is already included in the definition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS

structure Bin (S : FS D) where
  H : S.tape.Hist
  lo : S.tape.Cut
  hi : S.tape.Cut
  a : ℝ
  δ : ℝ
  valid : S.Valid H
  fine_lo : S.Fine lo
  fine_hi : S.Fine hi
  le : lo ≤ hi
  a_nonneg : 0 ≤ a
  δ_nonneg : 0 ≤ δ
  opt_lo : S.tape.Opt H a lo
  opt_hi : S.tape.Opt H (a + δ) hi
  sp : H.On S.tape.Sp
  sp_lo : S.tape.Sp lo
  sp_hi : S.tape.Sp hi

namespace Bin

variable {S : FS D} (b : S.Bin)

/-- Compatibility with surviving gates. -/
structure Respects (e : Gate →* Gate) : Prop where
  inj : Function.Injective e
  stable (g) : b.H.On (S.tape.Stable (Op.gate (e g)))
  stable_lo (g) : S.tape.Stable (Op.gate (e g)) b.lo
  stable_hi (g) : S.tape.Stable (Op.gate (e g)) b.hi

/-- Rank in bin. -/
def wt (X : S.tape.Cut) := len X - len b.lo

def mass := b.wt b.hi


/-- Degree in bin after further history `B`. -/
def score (B : S.tape.Hist) (X) :=
  S.tape.deg (B ++ b.H) X - S.tape.deg (B ++ b.H) b.lo + b.a * b.wt X

/-- Section length in bin. -/
def count (B : S.tape.Hist) (X) (w) :=
  len (S.tape.sec (B ++ b.H) X (b.a+w)) -
    len (S.tape.sec (B ++ b.H) b.lo (b.a+w))

/-- Whole section length in bin; for valid `B`, also the optimal value. -/
def value (B : S.tape.Hist) (w) := b.count B b.hi w

/-- A good cut in the bin interval. -/
structure Good (X : S.tape.Cut) : Prop where
  lo : b.lo ≤ X
  hi : X ≤ b.hi
  cut : S.Good X

structure Fine (X : S.tape.Cut) : Prop where
  lo : b.lo ≤ X
  hi : X ≤ b.hi
  cut : S.Fine X

/-- Validity for an additional history after the one defining the bin. -/
structure Valid (B : S.tape.Hist) : Prop where
  active : B.Active
  fine : B.On b.Fine

end Bin
end FS
end OAI.NumberTheory.ShaFiniteness
