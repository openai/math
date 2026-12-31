module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm

/-!
# Stamp-changing kites

Kite used for changing between stamps. At a given fee, after
whiskering with payloads (batches), its four tapes see through
the corners after applying a viewer. A kite can be found with
support in any prescribed bank; so commutes with all arrows with
support in a given region whose exterior can contain a bank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} (s : Station I)

namespace Stamp

def Fits (a : Stamp M) (c : Batch M.N) :=
  s.Before c.use a.text

def scale (a : Stamp M) (i : I) : ℝ :=
  s.unit a.mark i * (M.bench i).rank (a.aux i)

/-- Stamp assumptions (any bounded scale). -/
structure Lies (a : Stamp M) : Prop where
  allowed : Allowed s.U s.K s.F a.text
  mark : ∀ᶠ i in s.U.f, (a.mark i).For s.F ∧ s.Gate (a.mark i)
  spare : RoleSpare s.U a.text
  scale_bound : ∃ c, ∀ᶠ i in s.U.f, a.scale s i ≤ c

structure Scaled (a : Stamp M) (r : ℝ) : Prop extends a.Lies s where
  tends : Tendsto (a.scale s) s.U.f (𝓝 r)

def Balanced (a b : Stamp M) :=
  a.Lies s ∧ b.Lies s ∧ ∀ᶠ i in s.U.f, a.scale s i = b.scale s i

end Stamp

variable (M) in
/-- Two stamps, three corners, four arrows. -/
structure Kite (a b : Stamp M) where
  mid : Batch M.N
  left : Batch M.N
  right : Batch M.N
  la : Tape M a.batch left
  lm : Tape M mid left
  rb : Tape M b.batch right
  rm : Tape M mid right

namespace Kite
section
variable {a b : Stamp M} (k : Kite M a b)

/-- Property of every tape. -/
def Rig (Z : ∀ {u v}, Tape M u v → Prop) :=
  Z k.la ∧ Z k.lm ∧ Z k.rb ∧ Z k.rm

end

variable (M) in
/-- A kite provider builds on any region. -/
abbrev Provider := ∀ a b, Region M → Kite M a b

structure Flies (p : Lamps M) (B : Provider M) : Prop where
  support {a b} {r} : Stamp.Balanced s a b → BankZone s.U r →
    (B a b r).Rig fun f => f.Uses s.U r
  firm {a b} {r} : Stamp.Balanced s a b → BankZone s.U r →
    ∀ x c, Draftable s x c → a.Fits s c → b.Fits s c →
      (B a b r).Rig fun {u v} f =>
        Swarm s x (u.mul c) ∧ Swarm s x (v.mul c) ∧ (f.wr c).Neutral s p

def Lifts {p : Lamps M} (B : Provider M) (x : Qty) (P : Plate p) :=
  ∀ a b r, Stamp.Balanced s a b → BankZone s.U r →
    ∀ c, Draftable s x c → a.Fits s c → b.Fits s c →
      (B a b r).Rig fun f => (f.wr c).Fills s P P

end Kite

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
