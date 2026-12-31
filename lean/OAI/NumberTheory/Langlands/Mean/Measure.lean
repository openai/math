module

public import OAI.NumberTheory.Langlands.MeanBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Means extending probability measures -/

public section

namespace OAI.NumberTheory.Langlands.Mean

open MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- There is a mean agreeing with integration on all integrable functions. -/
theorem exists_integral :
    ∃ m : Mean X, ∀ f, Integrable f μ → m f = ∫ x, f x ∂μ := by
  let I : Submodule ℝ (X → ℝ) :=
    { carrier := {f | Integrable f μ}
      zero_mem' := integrable_zero _ _ _
      add_mem' := Integrable.add
      smul_mem' := Integrable.smul }
  let B : Submodule ℝ (X → ℝ) :=
    { carrier := {f | HasBound f}
      zero_mem' := show HasBound (0 : X → ℝ) from HasBound.const 0
      add_mem' := fun {a b} (h : HasBound a) (k : HasBound b) => HasBound.add h k
      smul_mem' := fun c _ (h : HasBound _) => HasBound.mul (HasBound.const c) h }
  let S := I ⊔ B
  have hi : I ≤ S := le_sup_left
  have hb : B ≤ S := le_sup_right
  let L : S →ₗ.[ℝ] ℝ := ⟨I.comap S.subtype,
    { toFun := fun f => ∫ x, f.val.val x ∂μ
      map_add' := fun f g => integral_add' f.property g.property
      map_smul' := fun c f => integral_smul c f.val.val }⟩
  have : PosSMulMono ℝ S := ⟨by
    intro c hc a b h x
    exact mul_le_mul_of_nonneg_left (h x) hc⟩
  obtain ⟨G,he,hg⟩ := riesz_extension (PointedCone.positive ℝ S) L
    (fun f hf => integral_nonneg (f := f.val.val) hf) (by
      intro y
      obtain ⟨i,hii,b,hbb,eq⟩ := Submodule.mem_sup.mp y.property
      change HasBound b at hbb
      obtain ⟨c,hc⟩ := HasBound.bddBelow hbb
      have h : -(i + fun _ => c) ∈ I := I.neg_mem (I.add_mem hii (integrable_const _))
      refine ⟨⟨⟨_,hi h⟩,h⟩, ?_⟩
      change 0 ≤ -(i + fun _ => c) + y.val
      rw [← eq, add_comm, ← sub_eq_add_neg, sub_nonneg]
      exact add_le_add_right (fun x => hc ⟨x,rfl⟩) _)
  obtain ⟨H,hh⟩ := G.exists_extend
  have e (f : X → ℝ) (hf : Integrable f μ) : H f = ∫ x, f x ∂μ :=
    (DFunLike.congr_fun hh ⟨f,hi hf⟩).trans (he ⟨_,hf⟩)
  refine ⟨⟨H, ?_, ?_⟩,e⟩
  · intro r
    simpa using e _ (integrable_const r)
  · intro f g hf hg' h
    change H f ≤ H g
    rw [← sub_nonneg,← map_sub]
    let x : S := ⟨g-f,S.sub_mem (hb hg') (hb hf)⟩
    exact (hg x (show 0 ≤ g-f from sub_nonneg.mpr h)).trans (DFunLike.congr_fun hh x).ge

/-- Restrict the sample space to any full-measure set (e.g., the support if
inner regular). -/
theorem exists_integral_subtype {s : Set X} (hs : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ m : Mean s, ∀ f, Integrable f μ → m (fun x => f x.val) = ∫ x, f x ∂μ := by
  classical
  obtain ⟨m,hm⟩ := exists_integral μ
  obtain ⟨a,ha⟩ := hs.exists
  let r (x) : s := if h : x ∈ s then ⟨x,h⟩ else ⟨a,ha⟩
  refine ⟨m.map r,fun f hf => ?_⟩
  have he : f =ᵐ[μ] (fun x => f (r x)) := hs.mono fun x hx => by simp [r,hx]
  exact (hm _ (hf.congr he)).trans (integral_congr_ae he.symm)

end OAI.NumberTheory.Langlands.Mean
