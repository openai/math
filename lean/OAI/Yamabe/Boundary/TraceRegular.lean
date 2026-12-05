module

public import OAI.Yamabe.Boundary.TraceBasic
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Sobolev.CompactEmbedding
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Sobolev.SobolevEmbedding

namespace OAI

/-!
Trace regularity and density of smooth boundary data.
-/

noncomputable section

namespace Yamabe.Boundary.TraceRegularity

open UnitAddTorus Sobolev Manifolds

local notation "T" => UnitAddTorus (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}

private lemma dense_synthesis {s : ℝ} (hs : (Fintype.card (Fin 3) : ℝ) / 2 < s) :
    DenseRange (Modes.toContinuous (E := E) hs) := by
  let R (v : E) : C(T, ℂ) →L[ℝ] C(T, E) :=
    .compLeftContinuous ℝ T (Complex.reCLM.smulRight v)
  let S := (Modes.toContinuous (E := E) hs).range
  have main (v : E) (g : C(T, ℂ)) : R v g ∈ S.topologicalClosure := by
    have hg : g ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure := by
      rw [span_mFourier_closure_eq_top]
      exact Submodule.mem_top
    refine map_mem_closure (R v).continuous hg ?_
    intro h hh
    suffices ∀ a : ℂ, R v (a • h) ∈ S from one_smul ℂ h ▸ this 1
    induction hh using Submodule.span_induction with
    | mem _ hn =>
      obtain ⟨n, rfl⟩ := hn
      intro a
      refine ⟨Modes.single n (((a.re - a.im) / 2) • v) +
        Modes.single (-n) (((a.re + a.im) / 2) • v), ?_⟩
      simp only [ContinuousLinearMap.coe_coe]
      ext x
      rw [map_add, ContinuousMap.add_apply, Modes.coe_toContinuous, Modes.coe_toContinuous,
        Modes.eval_single, Modes.eval_single, smul_smul, smul_smul, ← add_smul]
      change _ = (a * mFourier n x).re • v
      congr 1
      simp only [cas, mFourier_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    | zero => simp
    | add f g _ _ hi hj =>
      intro a
      erw [smul_add a f g, map_add]
      exact S.add_mem (hi a) (hj a)
    | smul _ _ _ hi =>
      intro a
      rw [smul_smul]
      exact hi _
  intro f
  let b := Module.finBasis ℝ E
  let g i : C(T, ℂ) := ⟨fun x => b.coord i (f x),
    Complex.continuous_ofReal.comp ((b.coord i).continuous_of_finiteDimensional.comp f.continuous)⟩
  have he : ∑ i, R (b i) (g i) = f := by
    ext x
    rw [ContinuousMap.sum_apply]
    exact b.sum_repr (f x)
  change f ∈ S.topologicalClosure
  exact he ▸ S.topologicalClosure.sum_mem fun _ _ => main _ _

public theorem smooth_eval_joint {k : ℕ} (h : k + 2 < m) :
    Smooth k (fun z : Trace m E × T => z.1.eval z.2) := by
  have hk : (Fintype.card (Fin 3) : ℝ) / 2 + k < (m : ℝ) - 1 / 2 := by
    have h' : (k : ℝ) + 2 < m := by exact_mod_cast h
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have he : Smooth k (fun z : Trace m E × (Fin 3 → ℝ) => z.1.eval (torusQuotient z.2)) := by
    apply Smooth.of_contDiff
    simpa using Modes.contDiff_eval_joint (E := E) hk
  rintro ⟨a, x⟩
  have hc : SmoothAt k (fun y : T => torusLog (y - x)) x :=
    smoothAt_pi.mpr fun i => (show SmoothAt k (coord (x i)) (x i) from smoothWithin_coord_circle (by simp)).comp_of_eq
      (smooth_apply i x) rfl
  have hs : Smooth k (fun v => v + torusLog x) := Smooth.of_contDiff (contDiff_id.add contDiff_const)
  have hi : SmoothAt k (fun z => (z.1, torusLog (z.2 - x) + torusLog x)) (a, x) :=
    smoothAt_fst.prodMk (hs.comp_smoothAt (hc.comp_of_eq smoothAt_snd rfl))
  simpa [Function.comp_def, torusQuotient_add] using he.comp_smoothAt hi

-- Keep the function abstract: avoids defeq through Fourier bases on `(∘)`.
omit [FiniteDimensional ℝ E] in
private lemma smooth_right {X : Type} [TopologicalSpace X] [Space X] {f : X → T → E} {n : ℕ∞}
    (hf : Smooth n (fun z : X × T => f z.1 z.2)) (x : X) : Smooth n (f x) :=
  hf.comp (smooth_const.prodMk smooth_id)

public theorem dense_smooth : Dense {a : Trace m E | Smooth ⊤ a.eval} := by
  refine Modes.dense_exists_coef.mono ?_
  intro a ha
  refine smooth_top.mpr fun k => ?_
  obtain ⟨b, hb⟩ := ha ((k + 3 : ℕ) - (1 : ℝ) / 2)
  have he : a.eval = b.eval := congrArg synthesize hb.symm
  rw [he]
  exact smooth_right (f := Modes.eval) (smooth_eval_joint (k := k) (m := k + 3) (by omega)) b

public theorem dense_smooth_continuousMap : Dense {f : C(T, E) | Smooth ⊤ (f : T → E)} := by
  have hh : (Fintype.card (Fin 3) : ℝ) / 2 < (3 : ℕ) - (1 : ℝ) / 2 := by norm_num
  refine ((dense_synthesis hh).dense_image (Modes.toContinuous hh).continuous dense_smooth).mono ?_
  rintro _ ⟨a, ha, rfl⟩
  simp only [Set.mem_ofPred_eq, Modes.coe_toContinuous]
  exact ha

end Yamabe.Boundary.TraceRegularity

end
end OAI

namespace OAI

/-! # Regularity and smooth density for trace spaces -/

public section

namespace Yamabe.Boundary

open Yamabe.Sobolev Yamabe.Manifolds

local notation "T" => UnitAddTorus (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ}

theorem Trace.smooth_eval_joint {k : ℕ} (h : k + 2 < m) :
    Smooth k (fun z : Trace m E × T => z.1.eval z.2) :=
  TraceRegularity.smooth_eval_joint h

theorem Trace.dense_smooth : Dense {a : Trace m E | Smooth ⊤ a.eval} :=
  TraceRegularity.dense_smooth

theorem Trace.dense_smooth_continuousMap : Dense {f : C(T, E) | Smooth ⊤ (f : T → E)} :=
  TraceRegularity.dense_smooth_continuousMap

end Yamabe.Boundary

end

end OAI
