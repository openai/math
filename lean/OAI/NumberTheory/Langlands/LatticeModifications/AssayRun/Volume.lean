module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Gazette
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Reprint
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bulletin
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
Pressure word volume dictionary, including changes of reference.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply PressureRoots
variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

lemma polarized_volume {w : Word l} (x : w.x = Badge.chip) :
    w.volume = w.s.weight w.a * w.s.harvest w.a := by
  rw [Word.volume, Schedule.sigma, Schedule.vol, Schedule.harvest,
    div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Schedule.yield, ClockData.nominal, ClockData.lenRR_real, ClockData.lenRR_real,
    S.clock.vol_zero, div_one]
  have pigment : S.clock.bleed (w.pigment i) =
      S.clock.polar (fun b : w.a.atSlot i => w.s.color b.1.col) (fun b => b.1.q) := by
    rw [ClockData.polar_eq_sum, Word.pigment, x, ← Finset.sum_attach]
    simp only [Finset.attach_eq_univ, map_sum, map_smul, ClockData.bleed_ink]
    rfl
  rw [pigment]

variable {y : ℕ → S.QuakeShape} {t : Terrain l y} {A : Badges} {w : Word l}

lemma Frontispiece.volume (f : Frontispiece t A w) :
    w.volume = t.sched.harvest A := by
  rw [polarized_volume f.x, f.sched, f.chips]
  simp [Schedule.weight, Terrain.sched]


lemma Frontispiece.reprinted (f : Frontispiece t A w) (r : S.Leg → ℝ) :
    (reprint w r).volume = (restore t.sched r).harvest A := by
  rw [polarized_volume (w := reprint w r) f.x]
  change (restore w.s r).weight w.a * (restore w.s r).harvest w.a = _
  rw [f.sched, f.chips]
  simp [Schedule.weight, restore]

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
