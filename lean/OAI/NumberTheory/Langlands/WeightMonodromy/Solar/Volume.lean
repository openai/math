module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Product-space integrability toolkit for detector strip and curtain volumes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open MeasureTheory Filter Set

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

structure Massing (μ : Measure X) (f : X → ℝ) (a : ℝ) : Prop where
  integrable : Integrable f μ
  value : (∫ x, f x ∂μ) = a

namespace Massing

variable {f g : X → ℝ} {a b : ℝ}

theorem of_integrable (h : Integrable f μ) : Massing μ f (∫ x, f x ∂μ) := ⟨h, rfl⟩

theorem zero : Massing μ (fun _ => 0) 0 := ⟨integrable_zero .., integral_zero ..⟩

theorem congr (h : Massing μ f a) (e : ∀ x, f x = g x) : Massing μ g a := funext e ▸ h

theorem eq (h : Massing μ f a) (e : a = b) : Massing μ f b := e ▸ h

theorem add (h : Massing μ f a) (j : Massing μ g b) :
    Massing μ (fun x => f x + g x) (a + b) :=
  ⟨h.integrable.add j.integrable,
   by rw [integral_add h.integrable j.integrable, h.value, j.value]⟩

theorem sub (h : Massing μ f a) (j : Massing μ g b) :
    Massing μ (fun x => f x - g x) (a - b) :=
  ⟨h.integrable.sub j.integrable,
   by rw [integral_sub h.integrable j.integrable, h.value, j.value]⟩

theorem scale (h : Massing μ f a) (c : ℝ) : Massing μ (fun x => c * f x) (c * a) :=
  ⟨h.integrable.const_mul c, by rw [integral_const_mul, h.value]⟩

theorem positive (h : Massing μ f a) (hn : ∀ x, 0 ≤ f x) : 0 ≤ a :=
  h.value ▸ integral_nonneg hn

theorem mono (h : Massing μ f a) (j : Massing μ g b) (hle : ∀ x, f x ≤ g x) : a ≤ b :=
  h.value ▸ j.value ▸ integral_mono h.integrable j.integrable hle

section
variable [SFinite μ] [SFinite ν] {p : X × Y → ℝ}

theorem swap (h : Massing (μ.prod ν) p a) :
    Massing (ν.prod μ) (p ∘ Prod.swap) a :=
  ⟨h.integrable.swap, (integral_prod_swap p).trans h.value⟩

theorem fiber (h : Massing μ f a) (hp : Measurable p)
    (hn : ∀ x, 0 ≤ p x)
    (hf : ∀ᵐ x ∂μ, Massing ν (fun y => p (x, y)) (f x)) : Massing (μ.prod ν) p a := by
  have he : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] f := hf.mono fun _ hx => hx.value
  have hi : Integrable p (μ.prod ν) := by
    refine (integrable_prod_iff hp.aestronglyMeasurable).mpr ⟨hf.mono (fun _ hx => hx.integrable), ?_⟩
    simp_rw [Real.norm_of_nonneg (hn _)]
    exact h.integrable.congr he.symm
  exact ⟨hi, by rw [integral_prod _ hi, integral_congr_ae he, h.value]⟩

end

theorem icc {a b : ℝ} (h : a ≤ b) :
    Massing volume (fun x => if a ≤ x ∧ x ≤ b then 1 else 0) (b - a) := by
  have hi : Massing volume ((Icc a b).indicator (fun _ => (1:ℝ))) (b - a) := by
    constructor
    · exact (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
    · rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le h, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
  exact hi.congr fun x => by simp only [indicator, mem_Icc]

theorem corridor [SFinite μ] (hf : Massing μ f a) (hg : Massing μ g b)
    (mf : Measurable f) (mg : Measurable g) (hle : ∀ x, f x ≤ g x) :
    Massing (volume.prod μ) (fun p => if f p.2 ≤ p.1 ∧ p.1 ≤ g p.2 then 1 else 0) (b - a) := by
  let w (p : X × ℝ) : ℝ := if f p.1 ≤ p.2 ∧ p.2 ≤ g p.1 then 1 else 0
  have : Massing (μ.prod volume) w (b - a) := by
    apply (hg.sub hf).fiber
    · exact .ite ((measurableSet_le (mf.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (mg.comp measurable_fst)))
        measurable_const measurable_const
    · intro x; dsimp [w]; split <;> norm_num
    · exact Eventually.of_forall fun x => icc (hle x)
  exact this.swap

end Massing

def triangle (a b x : ℝ) : ℝ := if x < 0 then 0 else max (a - b*x) 0

theorem triangle_nonneg (a b x : ℝ) : 0 ≤ triangle a b x := by
  unfold triangle; split
  · exact le_rfl
  · exact le_max_right ..

theorem massing_triangle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Massing volume (triangle a b) (a^2/(2*b)) := by
  have hab := div_nonneg ha hb.le
  have hi : Massing volume ((Icc 0 (a/b)).indicator (fun x => a - b*x)) (a^2/(2*b)) := by
    constructor
    · apply (integrable_indicator_iff measurableSet_Icc).mpr
      apply Continuous.integrableOn_Icc
      fun_prop
    · rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_sub (g := fun x => b * x) (continuous_const.intervalIntegrable ..)
          ((continuous_const.mul continuous_id').intervalIntegrable ..),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
      field_simp
      ring
  refine hi.congr fun x => ?_
  simp only [indicator, mem_Icc, triangle]
  by_cases hx : x < 0
  · simp [hx, hx.not_ge]
  simp only [ite_eq_right hx, and_iff_right (not_lt.mp hx), le_div_iff₀' hb]
  split
  · exact (max_eq_left (sub_nonneg.mpr ‹_›)).symm
  · exact (max_eq_right (sub_nonpos.mpr (not_le.mp ‹_›).le)).symm

theorem triangle_measurable {f g x : X → ℝ} (mf : Measurable f) (mg : Measurable g)
    (mx : Measurable x) : Measurable (fun z => triangle (f z) (g z) (x z)) :=
  .ite (measurableSet_lt mx measurable_const) measurable_const
    ((mf.sub (mg.mul mx)).max measurable_const)

theorem Massing.triangleProd [SFinite μ] {f : X → ℝ} {a b v : ℝ}
    (hf : Massing μ (fun z => f z ^ 2) v) (mf : Measurable f) (nf : ∀ z, 0 ≤ f z)
    (ha : 0 ≤ a) (hb : 0 < b) :
    Massing (volume.prod μ) (fun p => triangle (a*f p.2) b p.1) (a^2/(2*b) * v) := by
  have : Massing (μ.prod volume) (fun p => triangle (a*f p.1) b p.2) (a^2/(2*b) * v) := by
    apply (hf.scale _).fiber
    · exact triangle_measurable (measurable_const.mul (mf.comp measurable_fst))
        measurable_const measurable_snd
    · exact fun _ => triangle_nonneg ..
    · exact Eventually.of_forall fun z =>
        (massing_triangle (mul_nonneg ha (nf z)) hb).eq (by ring)
  exact this.swap

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
