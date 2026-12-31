module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Digits

/-!
# Digit cuts on packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

open Thick

/-- Width remaining after a digit cut. -/
def rest (D : ℝ) (ν : Digits) := D - ν.total

/-- A valid digit cut. -/
structure FitsCut (D : ℝ) (ν : Digits) : Prop where
  nonneg : 0 ≤ ν
  le : ν.total ≤ D

lemma digits_total_sub (μ ν : Digits) : Digits.total (μ - ν) = μ.total - ν.total :=
  eq_sub_iff_add_eq.mpr (by rw [← Digits.total_add, sub_add_cancel])

section
variable (D : ℝ)

@[simp] lemma rest_zero : rest D 0 = D := by simp [rest]

lemma rest_add (ν δ : Digits) : rest D (ν + δ) = rest D ν - δ.total := by
  unfold rest
  rw [Digits.total_add, sub_add_eq_sub_sub]

lemma rest_total (ν : Digits) : rest D ν + ν.total = D := sub_add_cancel ..

lemma rest_total_sub (μ ν : Digits) :
    rest D μ + Digits.total (μ - ν) = rest D ν := by
  rw [digits_total_sub, ← add_sub_assoc, rest_total]
  rfl

lemma rest_anti : Antitone (rest D) :=
  fun _ _ h => sub_le_sub_left (Digits.total_mono h) D

end

namespace FitsCut

variable {D : ℝ} {μ ν : Digits}

lemma zero (h : 0 ≤ D) : FitsCut D 0 := ⟨le_rfl, by simpa⟩

lemma single (q : Nat.Primes) {w : ℝ} (hw : 0 ≤ w) (hle : w ≤ D) :
    FitsCut D (Finsupp.single q w) :=
  ⟨Finsupp.single_nonneg.mpr hw, by simpa⟩

lemma mono (h : FitsCut D μ) (hν : 0 ≤ ν) (hle : ν ≤ μ) : FitsCut D ν :=
  ⟨hν, (Digits.total_mono hle).trans h.le⟩

lemma rest_nonneg (h : FitsCut D ν) : 0 ≤ rest D ν := sub_nonneg.mpr h.le

lemma rest_le (h : FitsCut D ν) : rest D ν ≤ D :=
  sub_le_self _ (Digits.total_nonneg h.nonneg)

lemma width_nonneg (h : FitsCut D ν) : 0 ≤ D := h.rest_nonneg.trans h.rest_le

lemma le_width (h : FitsCut D ν) (q : Nat.Primes) : ν q ≤ D :=
  (Digits.le_total h.nonneg q).trans h.le

lemma cut (h : FitsCut D ν) : Fold.Desk.Cut D (rest D ν) ν :=
  ⟨h.rest_nonneg, h.nonneg, (rest_total ..).le⟩

lemma add (h : FitsCut D ν) {δ : Digits} (hδ : FitsCut (rest D ν) δ) :
    FitsCut D (ν + δ) :=
  ⟨add_nonneg h.nonneg hδ.nonneg, by
    rw [Digits.total_add, add_comm]
    exact le_sub_iff_add_le.mp hδ.le⟩

lemma sub (h : FitsCut D μ) (hle : ν ≤ μ) :
    FitsCut (rest D ν) (μ - ν) :=
  ⟨sub_nonneg.mpr hle, by rw [digits_total_sub]; exact sub_le_sub_right h.le _⟩

lemma cut_sub (h : FitsCut D μ) (hle : ν ≤ μ) :
    Fold.Desk.Cut (rest D ν) (rest D μ) (μ - ν) :=
  ⟨h.rest_nonneg, sub_nonneg.mpr hle, (rest_total_sub ..).le⟩

end FitsCut

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
