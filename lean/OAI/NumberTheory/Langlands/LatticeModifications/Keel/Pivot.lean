module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Course
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Heading
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Peer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation

/-!
# Pivot theorem interface: inherit moves from the vertical counters

A sequence of ordinary (plain increment) steps that runs in the
vertical accounts runs at the flat course in the horizontal counter.
Strictly smaller aperture in the conclusion: allows staggering fees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open Supply PIT Course

variable {I : Type} {M : Machine I} {p : Lamps M}

/-- Keel laminate. Horizontal and vertical plates may share an
ambient *wide* lamp, not necessarily a bare one. -/
structure Laminate
    (J : UFrame ℕ) (s : Station I) (k : ℚ → Bool → Plate p)
    (v : ℕ → ℚ → Bool → Plate p) (a A : ℚ) (ε : ℕ → ℚ) : Prop
    extends Shaft J s k v A ε where
  pos : 0 < a
  wide : a < A
  base : Foundation s p
  pad : s.pad = 0
  face : s.F.Nonempty
  horizontal : (along s.F A k).Rates s (XP.head s.F A)
  vertical (j) : (along s.F A (v j)).Rates s (XP.head s.F A)

/-- Ordinary step data (width and yaw fixed). -/
structure Stride (M : Machine I) (n : ℕ) where
  year : I → Qty
  E : Battery M
  Y : Fin n → I → Tokens
  op (i) : StepOp (Y i) E

variable {n : ℕ} {s : Station I}

namespace Stride

structure Valid (t : Stride M n) (s : Station I) (w : Qty) (b : ℚ) : Prop where
  setup : Schedule.SetUp s ⟨w,t.year,b⟩ t.Y t.E
  quiet : Quiet s t.Y

@[instance_reducible]
def flat (t : ℕ → Stride M n) : Stride (machine M) n where
  year i := (t i.1).year i.2
  E i := (t i.1).E i.2
  Y k i := (t i.1).Y k i.2
  op k i := ((t i.1).op k).val i.2

end Stride

class PivotLaw : Prop where
  pivot
    {I : Type} {M : Machine I} {p : Lamps M}
    {J s} {k : ℚ → Bool → Plate p} {v a A ε}
    (L : Laminate J s k v a A ε)
    {n : ℕ} {w b} (live : XP.Live s.F a w b)
    (t : ℕ → Stride M n)
    (ok : ∀ᶠ j in J.f, (t j).Valid s w b)
    (run : ∀ᶠ j in J.f, RunsFee s s.Open
      (along s.F A (v j)) (XP.head s.F A) w b
      (fun i => Op.ofStep ((t j).op i))) :
    (Stride.flat t).Valid (station J s) w b ∧
    Peer.One (station J s) (duplex s.F a k)
      (XP.head s.F a) w b (Stride.flat t).op

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
