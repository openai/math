module

public import OAI.ArithmeticGeometry.Langlands.Word.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.Complex.Norm

/-!
# Coefficient field linking words and complex scalars

Bundle a number field and an integer-local channel with specified
complex embedding. Used for calibration in Papers 8/9.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Shared coefficient field with two embeddings and a copy of i. -/
structure Hub where
  K : Type
  [localNorm : NontriviallyNormedField K]
  [localField : LocalFld K]
  [ultra : IsUltrametricDist K]
  E : Type
  [field : Field E]
  [globalField : NumberField E]
  ι : E →+* K
  dense : DenseRange ι
  σ : E →+* ℂ
  i : E
  sigma_i : σ i = Complex.I

namespace Hub

open ArithmeticGeometry.Langlands

attribute [instance] localNorm localField ultra field globalField

variable (D : Hub)

/-- Residue characteristic. -/
abbrev ℓ : Nat.Primes := resChar D.K

/-- Coefficient words. -/
abbrev W := Word D.K

theorem i_sq : D.i ^ 2 = -1 := D.σ.injective (by simp [D.sigma_i])

/-- Scalars integral in the local field. -/
def R : Subring D.E := (integers D.K).toSubring.comap D.ι

theorem mem_R (x : D.E) : x ∈ D.R ↔ ‖D.ι x‖ ≤ 1 := Iff.rfl

/-- Channel map on integer scalars. -/
def loc : D.R →+* integers D.K :=
  (D.ι.comp D.R.subtype).codRestrict _ (fun x => x.2)

/-- Channel map onto words. -/
def red (k : ℕ) : D.R →+* D.W k := (Word.mk k).comp D.loc

/-- Complex comparison on integer scalars. -/
def active : D.R →+* ℂ := D.σ.comp D.R.subtype

@[simp] theorem coe_loc (x : D.R) : (D.loc x : D.K) = D.ι x := rfl

theorem red_apply (k : ℕ) (x : D.R) : D.red k x = Word.mk k (D.loc x) := rfl

theorem active_apply (x : D.R) : D.active x = D.σ x := rfl

theorem loc_injective : Function.Injective D.loc :=
  fun _ _ h => Subtype.ext (D.ι.injective (congrArg Subtype.val h))

theorem active_injective : Function.Injective D.active :=
  D.σ.injective.comp Subtype.val_injective

theorem dense_loc : DenseRange D.loc := by
  rw [Metric.denseRange_iff]
  intro y ε hε
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp D.dense y (min ε 1) (by positivity)
  have hm : x ∈ D.R := by
    rw [mem_R, ← sub_zero (D.ι x), ← dist_eq_norm_sub]
    apply le_trans (dist_triangle_max _ (y : D.K) _)
    rw [dist_comm, dist_zero_right]
    exact max_le (hx.le.trans (min_le_right ..)) y.2
  exact ⟨⟨x, hm⟩, hx.trans_le (min_le_left ..)⟩

theorem red_surjective (k : ℕ) : Function.Surjective (D.red k) := by
  have h : DenseRange (D.red k) :=
    Word.mk_surjective.denseRange.comp D.dense_loc Word.continuous_mk
  intro y
  have hy := h y
  rw [(isClosed_discrete _).closure_eq] at hy
  exact hy

end Hub
end OAI.NumberTheory.Langlands
