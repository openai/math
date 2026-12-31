module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Coupon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Armed

/-! Wrapping from an angular antenna. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Scale} {P : Season m}

namespace Station
variable (r : Station m s)

def Antenna (a : ℕ) : Prop :=
  ∃ (C : Climate r.g.S) (α β : r.g.K.Z → m.Note),
    (∀ {A B} (p : Port A B) (t), r.T.tag p t = C.tag p (t/√(m.size s))) ∧
    Angular.Armed r.g.F C α β a (s.M^83) ∧
    ∀ z, |z.1.toAdd| ≤ s.M^81 →
      Tunes s (α z) (r.f.book.a (r.g.C.tag z)) ∧ Tunes s (β z) (r.f.book.b (r.g.C.tag z))

def Funded (d : ℝ) : Prop :=
  ∀ b, (r.g.F.fee (r.g.box .low b)).total ≤ d * formatCost b

end Station

class Winding : Prop where
  wrap {E : Type} [Field E] [NumberField E] {m : Modem E}
      {I : Type} {U : UFrame I} {s : Frame U} {z : Network m s} :
    z.Valid → ∀ (a : ℕ) (d : ℝ), 0 < d →
    (∀ᶠ i in U.f, (z.r i).Antenna a ∧ (z.r i).Funded d) →
    ∃ pad, z.Offers pad

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
