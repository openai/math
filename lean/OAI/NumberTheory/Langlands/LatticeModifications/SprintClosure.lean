module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Prices in a tray race
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply
open scoped Topology

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {I : Type} {U : UFrame I}
  {s : I → Schedule c} {q : Fuel}

namespace Supply.Tray.Race

variable {T : Tray} {t : I → Tray}

lemma prices (r : T.Race U t) (d : 0 < q.d) (h : Schedule.Hues U T.badges s) :
    T.Prices U (fun i => q.rates (s i) (t i)) := by
  intro x hx y hy _ l
  obtain ⟨u,_,a⟩ := h x hx
  obtain ⟨v,p,b⟩ := h y hy
  have f := (r.lags hx hy).mp l
  have slim := f.slimmer (r.flight.big _ hx) rfl
  have e := (slim.boost f (r.flight.big _ hy) (r.flight.big _ hx) q.gears d 1 1).mul (a.div b p.ne')
  simp only [zero_mul] at e
  exact e.congr (fun i => (mul_div_mul_comm _ _ _ _).symm)


lemma aligned (r : T.Race U t) (d : 0 < q.d) (h : Schedule.Hues U T.badges s) :
    ∀ᶠ i in U.f, q.Aligned (s i) (t i) := by
  have e : ∀ᶠ i in U.f, ∀ x ∈ T.badges, ∀ y ∈ T.badges, T.lags x y →
      x.chip.speed ((t i).micro x) < y.chip.speed ((t i).micro y) := by
    simp only [eventually_all_finset, eventually_all]
    exact fun _ x _ y l =>
      ((r.lags x y).mp l).eventually_speed_lt (r.flight.big _ y) (r.flight.big _ x)
  filter_upwards [(r.prices d h).sorted,r.sync,e] with i p s e
  refine ⟨p.sync s, ?_⟩
  rw [← s.badges]
  exact fun _ x _ y _ l => e _ x _ y ((s.lags x y).mpr l)

end Supply.Tray.Race

theorem sprintKit : SprintKit := ⟨fun r d h => ⟨r.prices d h, r.aligned d h⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications
