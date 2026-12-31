module

public import OAI.NumberTheory.Langlands.Profile.Fee
import OAI.NumberTheory.Langlands.Profile.Tightening

/-! Vertical trimming (subtracting a constant). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open _root_.MeasureTheory Filter Set Topology
open scoped ENNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] (A : Profile G)

/-- Vertical trimming by a constant (negative parameter treated as zero). -/
def trim (r : ℝ) : Profile G where
  toFun x := max (A x - max r 0) 0
  isSignal := A.isSignal.map (g := fun x => max (x - max r 0) 0) (by fun_prop)
    (max_eq_right (sub_nonpos.mpr (le_max_right ..)))
  nonneg _ := le_max_right ..

lemma trim_apply (r : ℝ) (x) : A.trim r x = max (A x - max r 0) 0 := rfl

@[simp] lemma trim_zero : A.trim 0 = A := by
  ext; simp [trim_apply]

lemma trim_le (r : ℝ) : A.trim r ≤ A :=
  fun _ => max_le (sub_le_self _ (le_max_right ..)) (A.nonneg _)

lemma trim_antitone : Antitone A.trim := by
  intro r s h x
  rw [trim_apply,trim_apply]
  gcongr

lemma trim_pos {r : ℝ} {x} (h : 0 < A.trim r x) :
    A.trim r x + r ≤ A x := by
  rw [trim_apply, lt_max_iff] at h
  rw [trim_apply,max_eq_left ((h.resolve_right (lt_irrefl _)).le)]
  linarith [le_max_left r 0]

lemma continuous_trim (h : Continuous A) (r : ℝ) : Continuous (A.trim r) :=
  (h.sub continuous_const).max continuous_const

lemma exists_fee_trim {μ : Measure (TimeGroup G)} {t : ℝ≥0∞} (ht : t < A.fee μ) :
    ∃ r > 0, t < (A.trim r).fee μ := by
  obtain ⟨u,hu,hp,h⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hh : Tendsto (fun n => (A.trim (u n)).fee μ) atTop (𝓝 (A.fee μ)) := by
    apply tendsto_fee_mono (A.trim_antitone.comp hu.antitone)
    refine .of_forall fun x => ?_
    have hc : Continuous (fun r => A.trim r x) := by simp_rw [trim_apply]; fun_prop
    simpa [Function.comp_def] using (hc.tendsto 0).comp h
  obtain ⟨n,hn⟩ := (hh.eventually (lt_mem_nhds ht)).exists
  exact ⟨_,hp n,hn⟩

end OAI.NumberTheory.Langlands.Profile
