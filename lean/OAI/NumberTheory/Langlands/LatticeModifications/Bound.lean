module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Boarding
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Volume bound for the display

The Era rank cap is controlled by the palette-width norm, independently
of year or fee: use the pricing of the raw-era constant posters.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply PIT

lemma Schedule.bound_harvest {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    (s : Schedule c) (f : Face) (C : ℝ) :
    ∃ R, ∀ α : Badges, α.face ⊆ f → α.slots = f.slots →
      ‖α.dyes f‖ ≤ C → s.harvest α ≤ R := by
  let g := fun x : f → ℝ =>
    ∏ j ∈ f.slots, c.nominal (s.reference j) (fun a : f => s.color a) (f.focus j x)
  have cont : Continuous g :=
    continuous_finsetProd _ fun _ _ =>
      c.continuous_nominal continuous_const continuous_const
        (f.focus _).continuous_of_finiteDimensional
  obtain ⟨R,h⟩ := ((isCompact_closedBall 0 C).image cont).bddAbove
  refine ⟨R, fun α face slots size => h ⟨α.dyes f, ?_, ?_⟩⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using size
  · rw [Schedule.harvest, slots]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : (α.atSlot j).face ⊆ f :=
      (Finset.image_mono _ (Finset.filter_subset ..)).trans face
    rw [s.yield_eq j hj, ← Badges.dyes_slot]
    rfl

namespace Worth

open Custodian

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {q : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope q} {y : ℕ → S.QuakeShape}
  {s : Spire l}
  {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {b : Books h.gears}
  {r : PIT.Station I} {D : Deck r.U} {z : Booklet h b s.Pair}
  {H : Fleet R q} {t : Terrain l y} {P : Parade H t b}

lemma Parade.Display.bound [Serre.Available.{0}]
    (d : P.Display r D z) (base : Bases H l) (C : ℝ) :
    ∃ R : ℝ, ∀ᶠ i in r.U.f, ∀ α, ok r D i α → ‖r.here α.width‖ ≤ C →
      ∃ x ≤ R, (reg D z i α).Fiscal x := by
  obtain ⟨R,bound⟩ := t.sched.bound_harvest r.F C
  refine ⟨R, d.ready.days.mono ?_⟩
  intro i o α hα hc
  exact ⟨_, bound α hα.face hα.slots hc, d.prints.fiscal o base hα⟩

end Worth
end OAI.NumberTheory.Langlands.LatticeModifications
