module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Probe.Response
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Shutter.Patch

/-! Mask overlap test for a probe. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open ArithmeticIntersections OrderDual

variable {R : Arith} {K : Sky} {S : Static}
  {k : Seat R K} {F : Surface K S} {X : Shape K} {v : R.Place} {d : ℝ}

namespace Probe

variable (P : Probe k F X v d)

theorem read_patch (p : Shutter K) (A : Alphabet) :
    P.read (p.cut (⊤ : (F.slot X).Cut A)) = k.slot (P.pad A) P.w (p.patch X) := by
  rw [Shutter.cut_top, read, P.deck.read_into (p.mask X).starts P.wide]
  exact P.deck.read_top ((p.patch_mass X).trans_lt P.wide)

structure Sound : Prop extends P.Calibrated where
  patch (p q : Shutter K) (A : Alphabet) (e) :
    P.sensor.ol (p.cut (⊤ : (F.slot X).Cut A)) (q.cut ⊤) e =
      e.tapeOverlap v.canSpec k.l P.w d (p.patch X) (q.patch X)

end Probe

/-- All probes over R are sound, in good canonical specialization. -/
@[expose] def Audited (R : Arith) : Prop :=
  ∀ {K : Sky} {S : Static} {k : Seat R K} {F : Surface K S}
    {X : Shape K} {v : R.Place} [v.canSpec.Good] {d : ℝ}
    (P : Probe k F X v d), P.Sound

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
