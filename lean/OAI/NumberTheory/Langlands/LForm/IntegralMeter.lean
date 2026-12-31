module

public import OAI.NumberTheory.Langlands.LForm.LShift
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Meter.Proj

/-!
# Integral meters in a local model

A meter is integral in a form if every event projector is integral.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {X Y : FG C} {x y : LForm X}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {m : Meter (Sb X) S}

/-- Integrality of all event projectors. -/
def LForm.IntegralMeter (x : LForm X) (m : Meter (Sb X) S) : Prop :=
  ∀ a, x.Integral x (m.proj a)

namespace LForm

theorem integralMeter_of_measurable
    (h : ∀ a, MeasurableSet a → x.Integral x (m.proj a)) : x.IntegralMeter m := by
  intro a
  by_cases ha : MeasurableSet a
  · exact h a ha
  rw [m.proj_not_meas ha]
  exact integral_zero _ _

namespace IntegralMeter

theorem proj (h : x.IntegralMeter m) (a) : x.Integral x (m.proj a) := h a

theorem map (h : x.IntegralMeter m) (f : S → T) (hf : Measurable f) :
    x.IntegralMeter (m.map f hf) := by
  apply integralMeter_of_measurable
  intro a ha
  rw [Meter.proj_map _ _ ha]
  exact h _

theorem shift (h : x.IntegralMeter m) (s : ℝ) : (x.shift s).IntegralMeter m :=
  fun a => (h a).shift _

theorem inf (h : x.IntegralMeter m) (g : y.IntegralMeter m) :
    (x ⊓ y).IntegralMeter m := by
  intro a
  rw [integral_inf_iff]
  exact ⟨(h a).mono inf_le_left le_rfl, (g a).mono inf_le_right le_rfl⟩

theorem sup (h : x.IntegralMeter m) (g : y.IntegralMeter m) :
    (x ⊔ y).IntegralMeter m := by
  intro a
  rw [integral_sup_iff]
  exact ⟨(h a).mono le_rfl le_sup_left, (g a).mono le_rfl le_sup_right⟩

end IntegralMeter
end LForm
end OAI.NumberTheory.Langlands

/-! ## Gluing criterion for an integral projector -/

namespace OAI.NumberTheory.Langlands.LForm

open scoped Ac
open bip

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {X Y : FG C} {x y : LForm X} {S : Type*} [MeasurableSpace S]
variable (m : Meter (Sb X) S) {a : Set S}

theorem integral_proj_iff_restrict_le (hx : x.Integral x (m.proj a)) :
    x.Integral y (m.proj a) ↔
      x.restrict (m.cell a).incl_monic ≤ y.restrict (m.cell a).incl_monic := by
  constructor
  · intro h
    rw [le_restrict_iff]
    simpa using (x.restrict_integral (m.cell a).incl_monic).seq h
  · intro h
    have hx' : x.Integral (x.restrict (m.cell a).incl_monic)
        ((m.cell a).lift _ (m.proj_range a).le) := by
      rwa [integral_restrict_iff, Sb.lift_incl]
    have := (hx'.mono le_rfl h).seq (y.restrict_integral _)
    rwa [Sb.lift_incl] at this

theorem integral_compl (ha : MeasurableSet a) (hx : x.Integral x (m.proj a)) :
    x.Integral x (m.proj aᶜ) := by
  rw [m.proj_compl ha]
  exact x.integral_aid.sub hx

theorem integral_proj_iff_glue (ha : MeasurableSet a) :
    x.Integral x (m.proj a) ↔ ∀ P : LForm X,
      x.restrict (m.cell a).incl_monic ≤ P.restrict (m.cell a).incl_monic →
      x.restrict (m.cell aᶜ).incl_monic ≤ P.restrict (m.cell aᶜ).incl_monic → x ≤ P := by
  constructor
  · intro hx P h g
    rw [← integral_proj_iff_restrict_le m hx] at h
    rw [← integral_proj_iff_restrict_le m (integral_compl m ha hx)] at g
    rw [le_iff]
    simpa [m.proj_compl ha] using g.add h
  · intro h
    have hi : (lift (aid _) (m.proj a)).Monic := by
      intro s t e
      simpa using congrArg fst.act e
    have hx : x ≤ (x.sum x).restrict hi := by
      apply h
      · rw [le_restrict_iff, integral_restrict_iff, integral_to_sum_iff,
          Mor.seq_assoc, Mor.seq_assoc, lift_fst, lift_snd, Mor.seq_aid, Meter.incl_proj]
        exact ⟨x.restrict_integral _, x.restrict_integral _⟩
      · rw [le_restrict_iff, integral_restrict_iff, integral_to_sum_iff,
          Mor.seq_assoc, Mor.seq_assoc, lift_fst, lift_snd, Mor.seq_aid, m.compl_incl_proj ha]
        exact ⟨x.restrict_integral _, integral_zero _ _⟩
    rw [le_restrict_iff, integral_to_sum_iff, lift_snd] at hx
    exact hx.2

end OAI.NumberTheory.Langlands.LForm
