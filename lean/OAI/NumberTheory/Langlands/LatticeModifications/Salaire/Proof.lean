module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.CacheAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
public import OAI.NumberTheory.Langlands.PayProof
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.OnePinLaw.OnePin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Contract.Inspection
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Contract.Tender.Funding

/-!
Salary issue law, conditional on pod, Holder and upper laws, and bowl climbing.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

omit [Serre.Available] in
lemma ci (s : Staffed x U m Y) : U.CI := by
  obtain ⟨_, _, _, h⟩ := s
  exact ⟨_, h.decks.growing⟩

end Salaire

namespace Salaire

/-- Available at staffed years. -/
def Income : Prop :=
  ∀ [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face},
    Staffed x U m Y → Availability U (x.lamp m)

open ArithmeticShtukas.Bear
open scoped Wage
theorem proof [Hold.API] [Upper.Theorem] (one : OnePinLaw) (pod : PodLaw) (income : Income) :
    Law where
  bare_pays s good w := by
    have := ci s
    exact good.pays (income s) w
  issue := by
    intro _ K _ I S x U m Y g Z _ c k a X f inst valid anchor

    by_cases pilot : ∃ (B : g.Metal) (d : g.Frame B) (s : ℝ), B.Good s ∧ c.Tracks k a d f
    · obtain ⟨_, _, h⟩ := inst.canopy
      obtain ⟨r, fund⟩ := valid.rates
      have t : c.Tender k a f r := ⟨inst, valid, fund, income h.year, pilot⟩
      have := ci h.year
      obtain ⟨_, _, _, good, pins⟩ := t.pilot_pin
      obtain ⟨_, studio⟩ := inst.studio
      have : LengthComplete g.studio.heart.C :=
        inferInstanceAs (LengthComplete g.G)
      have based : (c.pod k a r).Based f := one.based studio inst.up t.ready good pins
      exact t.from_issuable (pod studio inst.up t.ready based t.funded)
    · refine ⟨X, fun _ => 𝟙 X, ?_⟩
      intro B s good d
      exact (pilot ⟨B, d, s, good, (anchor.resolve_left pilot) good d⟩).elim

end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
