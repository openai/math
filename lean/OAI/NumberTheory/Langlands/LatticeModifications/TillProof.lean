module

public import OAI.NumberTheory.Langlands.LatticeModifications.Counts
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Slide.Lens
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read

/-!
# Validity of pricing at an equipped till
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Collapse Lab CategoryTheory
open scoped NNRat

namespace Till.Equipped

variable {σ : Type} {L : Lab σ} {d : Direction L} [Module ℚ≥0 d.desk.E]
    {T : Till d} {dim : ℕ} (h : T.Equipped dim)
include h

theorem slide : Slide h.law.action T.home.P d.desk.v where
  display hz e := (h.moves e).display h.bench hz
  smul := h.v_smul

theorem shift (e X) :
    T.home.P.χ ((T.mark e).obj X) = Euler.shiftBy (rc (d.desk.v e)) (T.home.P.χ X) := by
  refine d.cone.ext_on_tube fun z hz => ?_
  have hw : z - rc (d.desk.v e) ∈ d.cone.tube := by simpa [mem_tube]
  rw [Euler.eval_shiftBy, ← h.bench.charge hz,
    ← sub_eq_add_neg, ← neg_sub z, ← h.bench.charge hw]
  exact (h.slide.display hz e).charge _

variable [Price.InitialAPI] [TrivialTheorem]

theorem laws : d.desk.Laws T.home.C.triCat T.sp T.home.P.χ where
  toReadLaw := (h.slide.plenty h.bench).readLaw _ _ (fun e => h.bench.add e) h.shift
  apart x _ := h.apart x
  line x _ := TrivialTheorem.diff_zero h.bench h.slide (h.thin x)

theorem reads {s} (hs : d.desk.Sound s) :
    d.desk.Reads T.home.C.triCat T.sp T.home.P.χ s (T.register.read s) :=
  T.register.read_spec s (h.laws.exists_reads hs)

theorem counts [RateTheorem] : T.register.Counts dim where
  bound := by
    intro s t r y hc a X
    obtain ⟨_, _, b, f, p⟩ := hc.budget
    have hz : rc a + ic y ∈ d.cone.ctube := by simpa [mem_ctube] using hc.nn
    refine (rate_good dim t.j t.c t.dep 1).bound (x := - rc a) h.bench h.slide ?_
      (h.reads hc.sound).add
      (h.laws.canBound hc.sound (h.reads hc.sound) b (by simp))
      hz zero_le_one hc.pos (by simpa using f) (by simpa using p) ?_ (h.top X)
    · intro z _ q
      apply Price.Strict.sends
      constructor
      · intro _ Y hY
        rw [sub_zero]
        exact (T.home.P.price z).high_iso hY (h.flat q Y).some
      · intro _ Y hY
        rw [add_zero]
        exact (T.home.P.price z).low_iso hY (h.flat q Y).some
    · simpa using hc.nn.fits.to_ic

theorem valid [RateTheorem] : T.Valid dim where
  toReady := h.toReady
  register := {
    direction := h.direction
    bench := h.bench
    top := h.top
    laws := h.laws
    reads := h.reads
    bound := by
      intro s t r y hc X
      simpa using h.counts.bound hc 0 X
  }

end Till.Equipped

public theorem proveTillLaw [Price.InitialAPI] [RateTheorem] [TrivialTheorem] : TillLaw :=
  ⟨fun h => h.valid⟩

public theorem proveCountsLaw [Price.InitialAPI] [RateTheorem] [TrivialTheorem] : CountsLaw :=
  ⟨fun h => h.counts⟩

end OAI.NumberTheory.Langlands.LatticeModifications
