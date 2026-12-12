module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Schedule
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.LiftConstruction
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.WindowScheduleOps
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ResourceBounds

/-!
# Patching prescriptions (proof) and board size facts
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open VolumeComparison Filter OAI.NumberTheory.Transcendence.Schanuel Presentation Batch

theorem schedule : Schedule where
  availability := eventually_calendar
  patch _ _ _ _ _ _ h :=
    ⟨h.finite,h.speed,fun _ => h.patch,h.settle⟩

variable {ι : Type} {G : Pod ι}

lemma cheap_polyn {J : Reg ι} (h : G.b.Polyn (fun i => Fintype.card (J i))) :
    Cheap G.W.toPace J :=
  h.mild_log (.of_forall fun _ => Fintype.card_pos)

lemma cheap_array (G : Pod ι) {K : Type} [Field K] (a : PrescribedBranch K) :
    Cheap G.W.toPace a.array :=
  cheap_polyn (ChargeScale.Polyn.const (Fintype.card (Fin a.d)))

variable {w : Board ℕ} {F : Pod ℕ} [OperatorBounds]

lemma Board.Speed.polyn (h : w.Speed) (f : F.Check) : F.b.Polyn w.N := by
  obtain ⟨C,h⟩ := h
  exact ChargeScale.Polyn.of_pow (k := 1) (C := C) ((h.filter_mono f.free).mono fun i hi => by
    rw [pow_one, ← div_eq_mul_inv, le_div_iff₀' (F.b.step_pos i), f.step]
    exact hi)

lemma Board.Speed.cheap (h : w.Speed) (f : F.Check) : Cheap F.W.toPace w.all := by
  apply cheap_polyn
  simpa only [show ∀ i, Fintype.card (w.all i) = w.N i from fun i => Fintype.card_fin _]
    using h.polyn f

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
