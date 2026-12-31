module

public import OAI.NumberTheory.Langlands.LatticeModifications.FlowsInto.Influx
public import OAI.NumberTheory.Langlands.LatticeModifications.Mates
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame
import OAI.NumberTheory.Langlands.LatticeModifications.Diadem.Match

/-!
# Citrus

For closure. Our choice of census given a reservoir. A crown gets approval
if high at the reservoir threshold, its epoch approved, and it is partnered by
an approved header. This implies both the influx property (can draw Epoch
properties from the reservoir), and access to the header infrastructure.
We will leverage the latter at the unary Ledger seam.

Here also prove supply (Basic) in the presence of the following assumptions:
* the reservoir flows;
* trace law;
* screen existence;
* guild's guarantees (swap-geometry).
Closure of the last three assumptions: see `Closure.CitrusClosure`. The first condition
is the user's obligation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Wall.Reservoir

variable (r : Reservoir)

/-- Explicit census for closure. -/
def citrus : Census where
  min := r.min
  accept {_F} _ _ {_S _p l I} _ _ {_g D} k :=
    D.High r.min ∧ r.accept (l.trace I) k.epoch ∧ k.Partner guild

theorem flowsInto_citrus : FlowsInto r r.citrus where
  le _ := le_rfl
  accept h := h.2.1

theorem citrus_mates : r.citrus.Mates guild := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ h
  exact h.2.2

theorem citrus_basic_of
    (av : ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      (l : S.Scope p) (I : Type) [Fintype I] [DecidableEq I],
      (l.setting I).Average (l.trace I))
    (screens : ∀ R, ScreenAPI R)
    (exchange : ∀ R, guild.Sound R)
    (flow : r.Flows) : r.citrus.Basic where
  high h := h.1
  issue {F} _ _ {S p l I} _ _ {g} D openD high := by
    let := screens (l.roster I)
    have rank := g.rankOne g.base
    obtain ⟨e,he⟩ := flow.issue D.A _ rank (high g.base) (av l I)
    obtain ⟨o,vo⟩ := D.spark openD
    obtain ⟨t,a⟩ := (exchange _).exists_hdr _ _ e.armed e.body o vo
    obtain ⟨k,eq,p⟩ := Crown.partner e a ((exchange _).valid a)
    exact ⟨k, high, eq.symm ▸ he, p⟩

theorem citrus_grafts_of (screens : ∀ R, ScreenAPI R)
    (exchange : ∀ R, guild.Sound R) : r.citrus.Grafts guild := by
  intro F _ _ S p l I _ _ g D k hk t a
  let := screens (l.roster I)
  obtain ⟨m, e, al⟩ := Crown.graft k.epoch ((exchange _).valid a)
  exact ⟨m,⟨hk.1,e.symm ▸ hk.2.1,t,a,al⟩,e,al⟩

end Wall.Reservoir
end OAI.NumberTheory.Langlands.LatticeModifications
