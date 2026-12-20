module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Marginal

/-!
# Affine charge on a positive window
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


open Momentum MeasureTheory

def charge (F : Frame S) (U : Set F.M) (a b : ℝ) :=
  U.indicator (fun k => a + b*k.fst)

def fee (F : Frame S) (U : Set F.M) (a b : ℝ) :=
  F.mass U * a + F.moment U * b

variable {F : Frame S} {U : Set F.M}

lemma charge_nn {a b : ℝ} (h : ∀ k ∈ U, 0 ≤ a + b*k.fst) (k) :
    0 ≤ charge F U a b k := indicator_nonneg h k

lemma charge_info (w : F.Window U) (a b : ℝ) :
    Integrable (charge F U a b) (Λ F.M) ∧
    ∫ k, charge F U a b k ∂(Λ F.M) = fee F U a b := by
  have ms := w.cell.isOpen.measurableSet
  obtain ⟨i,hi⟩ := w.bounded
  have f : Λ F.M U < ⊤ := (measure_mono hi).trans_lt (by rw [F.measure_slab]; exact ENNReal.ofReal_lt_top)
  have c : IntegrableOn (fun _ => a) U (Λ F.M) := integrableOn_const f.ne
  have r : IntegrableOn (fun k => k.fst) U (Λ F.M) := by
    apply (show IntegrableOn (fun _ => i.b) U (Λ F.M) from integrableOn_const f.ne).mono'
    · simp_rw [← F.inner_H]; fun_prop
    · filter_upwards [ae_restrict_mem ms] with k hk
      rw [Real.norm_eq_abs, abs_of_pos (i.pos.trans (hi hk).1)]
      exact (hi hk).2.le
  unfold IntegrableOn at c r
  refine ⟨(integrable_indicator_iff ms).mpr (c.add (r.const_mul _)), ?_⟩
  rw [charge, integral_indicator ms, integral_add c (r.const_mul _),
    integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm b]
  rfl

end OAI.NumberTheory.RankCircuits.Virtual
