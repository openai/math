module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.AirPlan.TourRise
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourSolo
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Song.Course.TourDepart
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourChime

/-!
# The row method

Assemble the season for songs.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup Real Digit Fr
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p}
  {W : World} {r A : ℝ}

namespace Song

variable {s : Song l}

theorem season [HaveKinematics] [HaveBridge] (hw : W.Ok)
    (h : s.Booked W.K) (t : s.ClearFor W) :
    Nonempty (s.Season W) := by
  obtain ⟨_, _, g⟩ := proper hw h.ready (h.soft t)
  exact g.season (h.runway hw t) (chime s W)

end Song

/-- The row API: dependence on heating shells and trajectory gears. -/
theorem rowAPI_of [HaveKinematics] [HaveBridge] [ShellAPI]
    (clasp : ∀ p : Nat.Primes, ClaspAPI p.val)
    (shape : ∀ p : Nat.Primes, ShapeAPI p.val) : RowAPI where
  method {F} _ _ {S} {p} l K N B hB err he := by
    have := clasp p
    have := shape p
    let plan : AirPlan := ⟨p, S.n, legCount S, K, N, B⟩
    obtain ⟨C, hC, θ, t⟩ := plan.threshold S.Idx he
    refine ⟨C, hC, fun _ => θ, fun H hH P hP q side x j r ho hx hj => ?_⟩
    let s := Song.row q side x j r
    let w : World := ⟨K, N, H, B, P, C, err⟩
    have hw : w.Ok := ⟨hB, hH, hP, hC, he⟩
    have hs : s.Booked w.K := Song.row_booked q side x j r ho hx
    have ht : s.ClearFor w := t j.m hj s.b
    obtain ⟨y⟩ := Song.season hw hs ht
    exact ⟨y.method⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
