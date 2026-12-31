module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Glide

/-!
# Raise kit

Internal supports for HarborWrites.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I D ι : Type} {M : Machine I} (s : Station I)
variable [AddCommGroup D]

/-- Common-width common-marker pair. -/
structure CoMarked (x : Qty) (a b : Batch M.N) : Prop where
  left : Swarm s x a
  right : Swarm s x b
  same : ∃ y m, Near s y x ∧
    (∀ᶠ i in s.U.f, Decked M i (a i) (s.K i) (y i) (m i) ∧
      Decked M i (b i) (s.K i) (y i) (m i) ∧
      (m i).slots = s.F.slots ∧ s.Gate (m i)) ∧
    (∃ c, ∀ᶠ i in s.U.f, weight M a i * s.unit m i ≤ c)

/-- Supports for ward valuation on packet contexts. -/
structure Raisin (o : Office M D) (h : Heading D ι) : Prop where
  rules {p} : Valuable s h p → o.Rules s p
  /-- Gild moves at common width preserve all ward rates. -/
  gild {x a b} (f : Tape M a b) :
    CoMarked s x a b →
    (∀ᶠ i in s.U.f, Gild M i (f.val i)) →
      f.Neutral s o.lamp ∧
      ∀ d, o.duo.zone x d → ∀ k, f.Fills s (o.duo.cut d k) (o.duo.cut d k)
  /-- Wage for shots by clearing contexts. -/
  paid {k} {p : Sheet M.N D} {f : Shot M p.box} :
    o.Pays s s.Open k p f → FreeParcel s p →
    ∀ x : Context M D, x.OK s → x.Use s p.box.use →
      ∀ a, o.duo.zone x.sheet.tag.width a →
        ∀ w, ((f.wl x.sheet.box).tape o.mask).Sends s
          (o.duo.cut a w) (o.duo.cut (a+p.tag.yaw) (w||k))

class RaiseKit : Prop where
  gives {I D ι : Type} {M : Machine I} {s : Station I} [AddCommGroup D]
      {o : Office M D} {h : Heading D ι} {B} :
    Ward s o.duo h B → h.Valid s.F → Raisin s o h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
