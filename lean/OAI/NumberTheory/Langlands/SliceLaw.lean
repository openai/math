module

public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.NumberTheory.Langlands.Score.RankedLaw
import Mathlib.Tactic.Linarith

/-!
# Restriction of the score distribution to a slice

Half-open bins, telescoping degrees. We put all measures in raw rank units.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

omit [CutOK L] in
theorem RankIcc.rk_cut {a b : L} (h : a ≤ b) (x : L) :
    rk (cut h x) = rk (x ⊓ b) - rk (x ⊓ a) := by
  rw [rk_eq, val_cut]
  have e := rk_sup_add_rk_inf (x ⊓ b) a
  rw [inf_assoc, inf_eq_right.mpr h] at e
  linarith

namespace Score

variable (F : Score L) {a b : L}

/-- Measure of the score in a cut. -/
def cutLaw (x : L) := (F.slice (bot_le (a := x))).law

instance (x : L) : IsFiniteMeasure (F.cutLaw x) := by unfold cutLaw; infer_instance

@[simp] theorem cutLaw_real_Ici (x : L) (s : ℝ) :
    (F.cutLaw x).real (Ici s) = rk (F.ge s ⊓ x) := by
  simp [cutLaw, RankIcc.rk_cut]

@[simp] theorem cutLaw_real_Ioi (x : L) (s : ℝ) :
    (F.cutLaw x).real (Ioi s) = rk (F.gt s ⊓ x) := by
  simp [cutLaw, RankIcc.rk_cut]

@[simp] theorem cutLaw_real_univ (x : L) :
    (F.cutLaw x).real univ = rk x := by
  simp [cutLaw, RankIcc.rk_eq]

theorem cutLaw_eq (x : L) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ t, μ.real (Ici t) = rk (F.ge t ⊓ x)) : F.cutLaw x = μ := by
  apply law_unique
  exact ⟨by infer_instance, fun t => by simp [h, RankIcc.rk_cut]⟩

@[simp] theorem cutLaw_top : F.cutLaw ⊤ = F.law := F.cutLaw_eq ⊤ (by simp)

@[simp] theorem cutLaw_bot : F.cutLaw ⊥ = 0 := F.cutLaw_eq ⊥ (by simp)

theorem cutLaw_slice (h : a ≤ b) :
    F.cutLaw b = F.cutLaw a + (F.slice h).law := by
  apply cutLaw_eq
  intro s
  rw [measureReal_add_apply, cutLaw_real_Ici, law_real_Ici, ge_slice, RankIcc.rk_cut]
  ring

theorem cutLaw_mono : Monotone F.cutLaw := fun _ _ hab => by
  rw [F.cutLaw_slice hab]
  exact le_add_of_nonneg_right bot_le

theorem cutLaw_le (x : L) : F.cutLaw x ≤ F.law :=
  (F.cutLaw_mono (show x ≤ ⊤ from le_top)).trans_eq F.cutLaw_top

theorem law_slice_le (h : a ≤ b) : (F.slice h).law ≤ F.law := by
  apply le_trans _ (F.cutLaw_le b)
  rw [F.cutLaw_slice h]
  exact le_add_of_nonneg_left bot_le

variable {F}

theorem L1.slice (hf : F.L1) (h : a ≤ b) : (F.slice h).L1 :=
  Integrable.mono_measure hf (F.law_slice_le h)

theorem L2.slice (hf : F.L2) (h : a ≤ b) : (F.slice h).L2 :=
  Integrable.mono_measure hf (F.law_slice_le h)

theorem L1.integrable_cutLaw (hf : F.L1) (x : L) : Integrable (fun t => t) (F.cutLaw x) :=
  hf.slice (bot_le (a := x))

end OAI.NumberTheory.Langlands.Score
