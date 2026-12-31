module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.WarmReflect

/-!
# Squeeze for unary coupons

Upper ABI. Given a raw reflection of a unary wage system,
Every-valid-fee strong peelability from promotion through steps,
with station trim rules and mixable geometry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar
open PIT Filter Supply
open scoped Ac

class SpringKit : Prop where
  green {I σ H : Type} {M : Machine I} {s : Station I} {p : Lamps M} {O : Orchard σ}
    [AddCommGroup H] {q : Annual s p O H} {h : Holders p} {panel : O.Fee → h.Panel} :
    h.Warm q panel → (∀ᶠ i in s.U.f, (p i).Good) → Mild s → O.native.Mixable → q.Promotes →
    ∀ a, O.Valid a → h.Green s (panel a)

variable {I σ H : Type} [AddCommGroup H] {M : Machine I}
variable {s : Station I} {p : Lamps M} {O : Orchard σ} {q : Annual s p O H}
variable {h : Holders p} {F : O.Fee → h.Panel}

theorem Annual.squeezed_of_green (w : h.Warm q F)
    (t : ∀ a, O.Valid a → h.Green s (F a)) : q.Squeezed := by
  intro a ha x y
  have f := w.frame a ha
  by_cases hx : s.F.White x
  · by_cases hy : s.F.White y
    · exact ((t a ha).weeds _ _ hx hy).ord f f
    · exact .mono (f.ordLE f) .top fun _ _ m => (hy m.white).elim
  · exact .mono (fun _ _ m => (hx m.white).elim) .bot (f.ordLE f)

theorem SpringKit.squeezed [SpringKit] (w : h.Warm q F) (g : ∀ᶠ i in s.U.f, (p i).Good)
    (m : Mild s) (o : O.native.Mixable) (u : q.Promotes) : q.Squeezed :=
  Annual.squeezed_of_green w (SpringKit.green w g m o u)

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
