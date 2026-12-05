module

public import OAI.Yamabe.Sobolev.SobolevEmbedding
public import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Sobolev.CompactEmbedding

namespace OAI

/-! # Manifolds derivatives and smoothness of Hartley series -/

public section
noncomputable section
namespace Yamabe.Sobolev
open Manifolds
open scoped ContDiff

variable {ι : Type*} [Fintype ι]

lemma smooth_cas {k : ℕ∞} (n : ι → ℤ) : Smooth k (cas n) := by
  rw [smooth_via_torus_iff, smooth_iff]
  simp only [cas_twrap]
  fun_prop

lemma diff_cas (n : ι → ℤ) (x : UnitAddTorus ι) :
    diff (cas n) x = cas (-n) x • casFreq n := by
  obtain ⟨x, rfl⟩ := torusQuotient_surjective x
  rw [diff_at_torusQuotient]
  exact (hasFDerivAt_cas_twrap n x).fderiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {s t : ℝ}

lemma weightedSquareSummable_hartleyCoefficient_of_smooth {f : UnitAddTorus ι → E}
    (hf : Smooth ⊤ f) (s : ℝ) : WeightedSquareSummable s (hartleyCoefficient f) := by
  rw [smooth_via_torus_iff, smooth_iff] at hf
  exact weightedSquareSummable_hartleyCoefficient_of_contDiff_infty hf s

lemma eval_modeOf_of_smooth {f : UnitAddTorus ι → E}
    (hs : (Fintype.card ι : ℝ) / 2 < s) (hf : Smooth ⊤ f) :
    (modeOf s f).eval = f :=
  eval_modeOf hs hf.continuous (weightedSquareSummable_hartleyCoefficient_of_smooth hf s)

namespace Modes

lemma smooth_evalAt {k : ℕ}
    (hs : (Fintype.card ι : ℝ) / 2 < s)
    (hk : (Fintype.card ι : ℝ) / 2 + k < s) :
    Smooth k (evalAt (E := E) hs) := by
  rw [smooth_via_torus_iff, smooth_iff]
  exact contDiff_evalAt hs hk

lemma smooth_eval {k : ℕ} (a : Modes ι E s)
    (hk : (Fintype.card ι : ℝ) / 2 + k < s) :
    Smooth k a.eval := by
  rw [smooth_via_torus_iff, smooth_iff]
  exact a.contDiff_eval hk

lemma diff_eval (a : Modes ι E s)
    (hle : t + 1 ≤ s) (ht : (Fintype.card ι : ℝ) / 2 < t)
    (x : UnitAddTorus ι) :
    diff a.eval x = (spatial hle a).eval x := by
  obtain ⟨x, rfl⟩ := torusQuotient_surjective x
  exact (diff_at_torusQuotient ..).trans (a.hasFDerivAt_eval hle ht x).fderiv

lemma dense_smooth_eval : Dense {a : Modes ι E s | Smooth ⊤ a.eval} := by
  refine dense_exists_coef.mono (fun a ha => smooth_top.mpr (fun k => ?_))
  obtain ⟨b, h⟩ := ha ((Fintype.card ι : ℝ) / 2 + k + 1)
  rw [show a.eval = b.eval by rw [eval, eval, h]]
  exact b.smooth_eval (lt_add_one _)

lemma smooth_eval_joint {k : ℕ}
    (hk : (Fintype.card ι : ℝ) / 2 + k < s) :
    Smooth k (fun z : Modes ι E s × UnitAddTorus ι => z.1.eval z.2) := by
  have hs : (Fintype.card ι : ℝ) / 2 < s := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h : Smooth k (fun z : (Modes ι E s →L[ℝ] E) × Modes ι E s => z.1 z.2) :=
    smooth_iff.mpr (contDiff_fst.clm_apply contDiff_snd)
  simpa [Function.comp_def] using
    h.comp (((smooth_evalAt hs hk).comp smooth_snd).prodMk smooth_fst)

end Modes
end Yamabe.Sobolev

end

end

end OAI
