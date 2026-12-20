module

public import OAI.NumberTheory.ShaFiniteness.Flags.Simple
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Layer extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval

variable {X : Type*} [Flags X] {x y : X}

variable {f g : Obj X → ℝ} {a b : ℝ}

theorem spread_pair [ScoreTheory X] (x y : X) :
    spread (fun U => pair (ind U) y) x = pair x y :=
  integral_layer_pair ..

theorem spread_len (x : X) : spread len x = len x :=
  (len_eq_cut x).symm

theorem spread_zero (hf : f ⊥ = 0) : spread f 0 = 0 := by
  simp [spread, layer_eq hf]

theorem spread_eq_integral (ht : f ⊤ = 0) (x : X) :
    spread f x = ∫ t, f (cut x t) := by
  simp [spread, layer, ht]

theorem spread_neg (f : Obj X → ℝ) (x : X) :
    spread (fun a => -f a) x = -spread f x := by
  rw [spread, spread, ← integral_neg]
  congr 1
  funext t
  simp only [layer]; split_ifs <;> ring

theorem spread_mul (c : ℝ) (f : Obj X → ℝ) (x : X) :
    spread (fun a => c * f a) x = c * spread f x := by
  rw [spread, spread, ← integral_const_mul]
  congr 1
  funext t
  simp only [layer]; split_ifs <;> ring

theorem spread_anchor (hf : f ⊥ = 0) (a : ℝ) :
    spread f (anchor a) = a * f ⊤ := by
  unfold spread
  rcases le_total 0 a with ha|ha
  · have e : layer f (anchor a) = (Ioc 0 a).indicator (fun _ => f ⊤) := by
      funext t
      simp only [layer, cut_anchor, indicator_apply, mem_Ioc]
      split_ifs <;> grind
    rw [e, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
    simp [ha]
  · have e : layer f (anchor a) = (Ioc a 0).indicator (fun _ => -f ⊤) := by
      funext t
      simp only [layer, cut_anchor, indicator_apply, mem_Ioc]
      split_ifs <;> grind
    rw [e, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
    simp [ha]

theorem spread_dil (hf : f ⊥ = 0) (ha : 0 ≤ a) (x : X) :
    spread f (dil a x) = a * spread f x := by
  rcases ha.eq_or_lt with e|h
  · rw [← e, dil_nonpos le_rfl, spread_zero hf, zero_mul]
  have e : layer f (dil a x) = fun t => layer f x (t / a) := by
    funext t
    simp [layer, cut_dil h, div_le_iff₀ h]
  rw [spread, e, Measure.integral_comp_div, abs_of_pos h, smul_eq_mul, spread]

variable [CutTheory X]

theorem Simple.spread_sub_spread (hx : Simple x) (hy : Simple y) (hf : f ⊥ = 0) :
    spread f x - spread f y = ∫ t, f (cut x t) - f (cut y t) := by
  rw [spread, spread, ← integral_sub (hx.integrable_layer hf) (hy.integrable_layer hf)]
  simp [layer]

theorem Simple.spread_shift (hx : Simple x) (hf : f ⊥ = 0) (a : ℝ) :
    spread f (OAI.NumberTheory.HeckeWeil.AR.shift x a) = spread f x + a * f ⊤ := by
  rw [← sub_eq_iff_eq_add, ← spread_anchor hf, anchor,
    (hx.shift a).spread_sub_spread (simple_zero.shift a) hf]
  simp_rw [cut_shift, ← layer_eq hf]
  exact integral_sub_right_eq_self _ _

theorem Simple.spread_eq (hx : Simple x) (hf : f ⊥ = 0) (h : InCap a b x) :
    spread f x = a * f ⊤ + ∫ t in Ioc a b, f (cut x t) := by
  rw [← sub_eq_iff_eq_add', ← spread_anchor hf,
    hx.spread_sub_spread (simple_anchor _) hf,
    ← integral_indicator measurableSet_Ioc]
  congr 1
  funext t
  simp only [cut_anchor, indicator_apply, mem_Ioc]
  by_cases ht : t ≤ a
  · simp [ht, h.cut_top ht, ht.not_gt]
  by_cases ht' : t ≤ b
  · simp [ht, not_le.mp ht, ht', hf]
  simp [ht, ht', hf, h.cut_bot (not_le.mp ht')]

theorem spread_ind (hf : f ⊥ = 0) (U : Obj X) :
    spread f (ind U) = f U := by
  rw [(simple_ind _).spread_eq hf (inCap_ind _)]
  have e : (∫ t in Ioc 0 1, f (cut (ind U) t)) = ∫ _t : ℝ in Ioc 0 1, f U :=
    setIntegral_congr_fun measurableSet_Ioc (by
      intro t ht; simp only [cut_ind_of_mem _ ht.1 ht.2])
  rw [e]
  simp [Real.volume_real_Ioc]

theorem Simple.spread_add (hx : Simple x) (hf : f ⊥ = 0) (hg : g ⊥ = 0) :
    spread (fun a => f a + g a) x = spread f x + spread g x := by
  unfold spread
  rw [← integral_add (hx.integrable_layer hf) (hx.integrable_layer hg)]
  congr 1
  funext t
  simp only [layer]; split_ifs <;> ring

theorem Simple.spread_mono (hx : Simple x) (hf : f ⊥ = 0) (hg : g ⊥ = 0)
    (ht : f ⊤ = g ⊤) (hle : ∀ t, f (cut x t) ≤ g (cut x t)) :
    spread f x ≤ spread g x :=
  integral_mono (hx.integrable_layer hf) (hx.integrable_layer hg)
    (fun _ => by simp [layer, ht, hle])

/-- Pointwise submodularity of the layer extension. -/
theorem Simple.spread_inf_sup (hx : Simple x) (hy : Simple y) (hf : f ⊥ = 0)
    (h : ∀ t, f (cut x t ⊓ cut y t) + f (cut x t ⊔ cut y t)
      ≤ f (cut x t) + f (cut y t)) :
    spread f (x ⊓ y) + spread f (x ⊔ y) ≤ spread f x + spread f y := by
  have i := (hx.inf hy).integrable_layer hf
  have j := (hx.sup hy).integrable_layer hf
  have u := hx.integrable_layer hf
  have v := hy.integrable_layer hf
  unfold spread
  rw [← integral_add i j, ← integral_add u v]
  refine integral_mono (i.add j) (u.add v) ?_
  intro t
  simp only [layer, cut_inf, cut_sup]
  linarith [h t]

end OAI.NumberTheory.ShaFiniteness
