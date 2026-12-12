module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketTag
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketDeviation
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketTest
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketStamp
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs

/-!
# The letter

Which marking to request for a specific offset at level m.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix
open MeasureET Curves L Filter Arith.Local

variable {T U F : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
    [Fintype F] [DecidableEq F] {C : Core T F} {ρ : GQ →* GL T ZHat}
    {R : TraceRep C ρ} {p : Nat.Primes}

namespace Test

variable (s : Test p T U)

/-- Column tested, zero-extended. -/
def column (F : Type) (K : Type) [CommRing K] : F ⊕ T → K :=
  Sum.elim 0 (s.vec K)

/-- Input label. -/
def ink (F : Type) (m : ℕ) (x : ℤ) : F ⊕ T → ZMod (p.val^m) :=
  (x : ZMod (p.val^m)) • s.column F _

def CarriesAll (ρ : GQ →* GL T ZHat) : Prop :=
  ∀ σ, s.Carries ((ρ σ).val.map (ZHat.proj p)) (cycQ p σ).val

structure Letter {K : ℝ} {m : ℕ} (D : Address R p) (d : Offset s.c s.α K m)
    (t : Tag C p m) {j : ℕ} (S : Stamp R p m j t.A) : Prop where
  bias : t.b = s.S.bias d.u d.v
  receipt : S.Receipt t.mark D (s.ink F m d.x)

/-- Availability of expected degree and good geometry. -/
def Letters (D : Address R p) (bad : Set ℕ) (J : ℕ) : Prop :=
  ∃ (H K : ℝ), 2 ≤ H ∧ ∃ᶠ k : ℕ in atTop,
    ∀ w : ℕ, ∀ N : ℝ, 0 < N →
      ∃ᶠ m : ℕ in atTop, ∃ (d : Offset s.c s.α K m)
        (t : Tag C p m) (S : Stamp R p m (J*m) t.A),
        s.Letter D d t S ∧ t.Fair H ∧ t.Good s.W k N ∧ t.Terminal s.W H k w N ∧
        ∀ q : Nat.Primes, q.val ∉ bad → MumfordTate.F.GoodModel C.toBase t.A q.val

end Test

def LetterTheorem : Prop :=
  ∀ {T U F : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
    [Fintype F] [DecidableEq F] {C : Core T F} {ρ : GQ →* GL T ZHat}
    {R : TraceRep C ρ} {p : Nat.Primes} (s : Test p T U) (D : Address R p) bad J,
    Function.Surjective (cycQ p) → s.Arch C.P.val → s.CarriesAll ρ →
    D.Service bad → 0 < J → s.Letters D bad J

end OAI.NumberTheory.Transcendence.MumfordTate.B
