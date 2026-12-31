module

public import OAI.NumberTheory.Langlands.Slab
public import OAI.NumberTheory.Langlands.Score.ExtLevel
public import OAI.NumberTheory.Langlands.SliceLaw
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bins and integrals

Distribution of a score on a half-open slab. Fine subdivision in
which each bin may collapse to a representative; absolute errors
can be charged to integrals of an arbitrarily small allowance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set Filter

namespace Slab

/-- Real upper ray. -/
def upper (r : EReal) : Set ℝ := {x | r ≤ x}

@[simp] theorem upper_bot : upper ⊥ = univ := by ext; simp [upper]
@[simp] theorem upper_top : upper ⊤ = ∅ := by ext; simp [upper]
@[simp] theorem upper_coe (r : ℝ) : upper r = Ici r := by ext; simp [upper]

theorem upper_antitone : Antitone upper := fun _ _ h _ hx => h.trans hx

theorem measurableSet_upper (r) : MeasurableSet (upper r) := by
  induction r <;> simp [measurableSet_Ici]

variable (s : Slab)

theorem bin_eq_sdiff : s.bin = upper s.a \ upper s.b := by ext; simp [bin, upper]

theorem measurableSet_bin : MeasurableSet s.bin := by
  rw [s.bin_eq_sdiff]
  exact (measurableSet_upper _).diff (measurableSet_upper _)

variable {μ : Measure ℝ}

theorem measureReal_bin [IsFiniteMeasure μ] :
    μ.real s.bin = s.diff (fun r => μ.real (upper r)) := by
  rw [bin_eq_sdiff]
  exact measureReal_sdiff (upper_antitone s.le) (measurableSet_upper _)

theorem measureReal_concat [IsFiniteMeasure μ] (t : Slab) (h) :
    μ.real (s.concat t h).bin = μ.real s.bin + μ.real t.bin := by
  simp only [measureReal_bin, diff_concat]

theorem integral_bin {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∫ x in s.bin, f x ∂μ = s.diff (fun r => ∫ x in upper r, f x ∂μ) := by
  rw [bin_eq_sdiff]
  exact setIntegral_sdiff (measurableSet_upper _) hf.integrableOn (upper_antitone s.le)

theorem integral_concat (t : Slab) (h) {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∫ x in (s.concat t h).bin, f x ∂μ = ∫ x in s.bin, f x ∂μ + ∫ x in t.bin, f x ∂μ := by
  simp only [integral_bin _ hf, diff_concat]

end Slab

namespace Score

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (F : Score L)

@[simp] theorem law_upper (r : EReal) :
    F.law.real (Slab.upper r) = rk (F.geE r) := by
  induction r <;> simp

@[simp] theorem cutLaw_upper (p : L) (r : EReal) :
    (F.cutLaw p).real (Slab.upper r) = rk (F.geE r ⊓ p) := by
  induction r <;> simp

theorem law_bin (s : Slab) :
    F.law.real s.bin = s.diff (fun r => rk (F.geE r)) := by
  simp only [s.measureReal_bin, law_upper]

theorem cutLaw_bin (p : L) (s : Slab) :
    (F.cutLaw p).real s.bin = s.diff (fun r => rk (F.geE r ⊓ p)) := by
  simp only [s.measureReal_bin, cutLaw_upper]

end Score

namespace Slab

/-- A nonnegative integrable error which can dominate movement in fine bins. -/
structure Allowance (μ : Measure ℝ) where
  cost : ℝ → ℝ
  nonneg : ∀ x, 0 ≤ cost x
  integrable : Integrable cost μ
  fine : ∃ δ K : ℝ, 0 < δ ∧ ∀ s : Slab, Narrow s δ ∨ Outer s K →
    ∃ y : ℝ, ∀ x ∈ s.bin, |x - y| ≤ cost x

variable {μ : Measure ℝ}

/-- Induct from bins with allowance-dominated movement. -/
theorem Allowance.induction (A : Allowance μ) {p : Slab → Prop}
    (small : ∀ s (y : ℝ), (∀ x ∈ s.bin, |x - y| ≤ A.cost x) → p s)
    (add : ∀ s t (h : s.b = t.a), p s → p t → p (concat s t h))
    (s : Slab) : p s := by
  obtain ⟨δ, K, hδ, hs⟩ := A.fine
  apply induction_fine hδ K _ add
  intro t ht
  obtain ⟨y, hy⟩ := hs t ht
  exact small t y hy

private def tailError (K : ℝ) : ℝ → ℝ :=
  {x | K ≤ |x|}.indicator (fun x => |x|)

theorem exists_allowance [IsFiniteMeasure μ] (hi : Integrable (fun x => x) μ)
    {ε : ℝ} (hε : 0 < ε) : ∃ A : Allowance μ, ∫ x, A.cost x ∂μ ≤ ε := by
  have nn (K x) : 0 ≤ tailError K x := indicator_nonneg (fun _ _ => abs_nonneg _) _
  have it (K) : Integrable (tailError K) μ :=
    hi.abs.indicator (measurableSet_le measurable_const (by fun_prop))
  have hlim : Tendsto (fun K => ∫ x, tailError K x ∂μ) atTop (nhds (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun K => (it K).1) ?_ hi.abs ?_
    · refine .of_forall fun K => .of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (nn K x)]
      by_cases h : K ≤ |x| <;> simp [tailError, h]
    · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |x|] with K hK
      simp [tailError, hK.not_ge]
  rw [integral_zero] at hlim
  obtain ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  change (∫ x, tailError K x ∂μ) < ε / 2 at hK
  have pos : 0 < μ.real univ + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  let δ := (ε / 2) / (μ.real univ + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) pos
  refine ⟨⟨fun x => δ + tailError K x, fun x => add_nonneg hδ.le (nn K x),
    (integrable_const δ).add (it K), δ, K, hδ, ?_⟩, ?_⟩
  · rintro s (⟨y, ha, hb⟩ | out)
    · refine ⟨y, fun x hx => le_trans ?_ (le_add_of_nonneg_right (nn K x))⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (ha.trans hx.1))),
        sub_le_iff_le_add']
      exact EReal.coe_le_coe_iff.mp (hx.2.le.trans hb)
    · refine ⟨0, fun x hx => le_trans ?_ (le_add_of_nonneg_left hδ.le)⟩
      rw [sub_zero, tailError, indicator_of_mem (show x ∈ {x | K ≤ |x|} from out.le_abs hx)]
  · dsimp only
    rw [integral_add (integrable_const _) (it K), integral_const, smul_eq_mul]
    have eq : δ * (μ.real univ + 1) = ε / 2 := div_mul_cancel₀ _ pos.ne'
    linarith only [eq, hK, hδ]

end Slab
end OAI.NumberTheory.Langlands
