module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Iterated finite-difference bounds

`Good p w f a` controls finite differences of *all* orders by the same
weighted bound with factor `bill (p u)` per shift. We use it instead of
a Fourier cutoff definition of bandlimited functions in the proof of
positive deconvolution. Products satisfy the bound with summed prices
`p`, with no combinatorial losses.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Width

open Real (exp)
open Filter Topology MeasureTheory

/-- Expense per difference step at price `t`. -/
def bill (t : ℝ) := t * exp t

lemma bill_nonneg {t} (h : 0 ≤ t) : 0 ≤ bill t :=
  mul_nonneg h (Real.exp_pos _).le

lemma bill_mono {s t} (h : 0 ≤ s) (hle : s ≤ t) : bill s ≤ bill t :=
  mul_le_mul hle (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le (h.trans hle)

variable {G : Type} [AddCommGroup G]

def delta (u : G) (f : G → ℝ) (x : G) := f (x + u) - f x

def iterDiff : List G → (G → ℝ) → G → ℝ
  | [], f => f
  | u :: l, f => iterDiff l (delta u f)

@[simp] lemma iterDiff_nil (f : G → ℝ) : iterDiff [] f = f := rfl

lemma iterDiff_cons (u : G) (l : List G) (f : G → ℝ) :
    iterDiff (u :: l) f = iterDiff l (delta u f) := rfl


@[simp] lemma iterDiff_zero (l : List G) : iterDiff l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have : delta u (0 : G → ℝ) = 0 := funext fun _ => sub_self _
    rw [iterDiff_cons, this, ih]

lemma iterDiff_add (l : List G) (f g : G → ℝ) (x : G) :
    iterDiff l (fun y => f y + g y) x = iterDiff l f x + iterDiff l g x := by
  induction l generalizing f g with
  | nil => rfl
  | cons u l ih =>
    have : delta u (fun y => f y + g y) = fun y => delta u f y + delta u g y := by
      ext; unfold delta; ring
    rw [iterDiff_cons, this, ih]
    rfl

lemma iterDiff_sub (l : List G) (f g : G → ℝ) (x : G) :
    iterDiff l (fun y => f y - g y) x = iterDiff l f x - iterDiff l g x := by
  apply eq_sub_of_add_eq
  rw [← iterDiff_add]
  simp only [sub_add_cancel]

lemma iterDiff_const_mul (l : List G) (c : ℝ) (f : G → ℝ) (x : G) :
    iterDiff l (fun y => c * f y) x = c * iterDiff l f x := by
  induction l generalizing f with
  | nil => rfl
  | cons u l ih =>
    have : delta u (fun y => c * f y) = fun y => c * delta u f y :=
      funext fun _ => (mul_sub _ _ _).symm
    rw [iterDiff_cons, this, ih]; rfl

lemma iterDiff_translate (l : List G) (u : G) (f : G → ℝ) (x : G) :
    iterDiff l (fun y => f (y + u)) x = iterDiff l f (x + u) := by

  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    have : delta v (fun y => f (y + u)) = fun y => delta v f (y + u) := by
      ext y; unfold delta; rw [add_right_comm y]
    rw [iterDiff_cons, this, ih]; rfl

lemma iterDiff_comp {H : Type} [AddCommGroup H] (t : H → G)
    (ht : ∀ x y, t (x + y) = t x + t y)
    (l : List H) (f : G → ℝ) (x : H) :
    iterDiff l (fun y => f (t y)) x = iterDiff (l.map t) f (t x) := by
  induction l generalizing f with
  | nil => rfl
  | cons u l ih =>
    have : delta u (fun y => f (t y)) = fun y => delta (t u) f (t y) := by
      ext y; simp only [delta, ht]
    rw [iterDiff_cons, this, ih]; rfl

lemma tendsto_iterDiff {ι : Type} {l : Filter ι} {f : ι → G → ℝ} {g : G → ℝ}
    (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) (v : List G) (x : G) :
    Tendsto (fun i => iterDiff v (f i) x) l (𝓝 (iterDiff v g x)) := by
  induction v generalizing f g with
  | nil => exact h x
  | cons u v ih =>
    exact ih (f := fun i => delta u (f i)) (g := delta u g)
      (fun y => (h (y + u)).sub (h y))

section Integral

variable {ι : Type} [MeasurableSpace ι] {μ : Measure ι} {f : ι → G → ℝ}


lemma integrable_iterDiff (hf : ∀ x, Integrable (fun i => f i x) μ)
    (l : List G) (x : G) : Integrable (fun i => iterDiff l (f i) x) μ := by
  induction l generalizing f with
  | nil => exact hf x
  | cons u l ih =>
    exact ih (f := fun i => delta u (f i)) (fun y => (hf (y + u)).sub (hf y))

lemma iterDiff_integral (hf : ∀ x, Integrable (fun i => f i x) μ)
    (l : List G) (x : G) :
    iterDiff l (fun y => ∫ i, f i y ∂μ) x = ∫ i, iterDiff l (f i) x ∂μ := by
  induction l generalizing f with
  | nil => rfl
  | cons u l ih =>
    have he : delta u (fun y => ∫ i, f i y ∂μ) = fun y => ∫ i, delta u (f i) y ∂μ :=
      funext fun y => (integral_sub (hf (y + u)) (hf y)).symm
    rw [iterDiff_cons, he]
    exact ih (f := fun i => delta u (f i)) (fun y => (hf (y + u)).sub (hf y))

end Integral

def tab (p : G → ℝ) (l : List G) : ℝ := (l.map (bill ∘ p)).prod

omit [AddCommGroup G] in
@[simp] lemma tab_nil (p : G → ℝ) : tab p [] = 1 := rfl
omit [AddCommGroup G] in
lemma tab_cons (p : G → ℝ) (u : G) (l : List G) :
    tab p (u :: l) = bill (p u) * tab p l := rfl


variable {p q w v f g : G → ℝ} {a b : ℝ}

omit [AddCommGroup G] in
lemma tab_nonneg (hp : ∀ u, 0 ≤ p u) (l : List G) : 0 ≤ tab p l := by
  induction l with
  | nil => exact zero_le_one
  | cons u l ih => exact mul_nonneg (bill_nonneg (hp u)) ih

omit [AddCommGroup G] in
lemma tab_mono (hp : ∀ u, 0 ≤ p u) (hle : ∀ u, p u ≤ q u) (l : List G) :
    tab p l ≤ tab q l := by
  induction l with
  | nil => exact le_rfl
  | cons u l ih =>
    exact mul_le_mul (bill_mono (hp u) (hle u)) ih (tab_nonneg hp l)
      (bill_nonneg ((hp u).trans (hle u)))

/-- Admissible price and weight. -/
structure Weight (p w : G → ℝ) : Prop where
  price : ∀ u, 0 ≤ p u
  nonneg : ∀ x, 0 ≤ w x
  shift : ∀ x u, w (x + u) ≤ exp (p u) * w x

theorem Weight.mul (hw : Weight p w) (hv : Weight q v) :
    Weight (fun u => p u + q u) (fun x => w x * v x) where
  price u := add_nonneg (hw.price u) (hv.price u)
  nonneg x := mul_nonneg (hw.nonneg x) (hv.nonneg x)
  shift x u := by
    rw [Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul (hw.shift x u) (hv.shift x u) (hv.nonneg _)
      (mul_nonneg (Real.exp_pos _).le (hw.nonneg x))

/-- The all-orders bound. -/
structure Good (p w f : G → ℝ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  bound : ∀ l x, |iterDiff l f x| ≤ a * tab p l * w x


namespace Good

theorem zero (p w : G → ℝ) : Good p w 0 0 where
  nonneg := le_rfl
  bound := by simp

theorem eval (h : Good p w f a) (x) : |f x| ≤ a * w x := by
  simpa only [iterDiff_nil, tab_nil, mul_one] using h.bound [] x

theorem mono (h : Good p w f a) (hw : Weight p w) (hab : a ≤ b) :
    Good p w f b where
  nonneg := h.nonneg.trans hab
  bound l x := (h.bound l x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hab (tab_nonneg hw.price l)) (hw.nonneg x))

theorem add (hf : Good p w f a) (hg : Good p w g b) :
    Good p w (fun x => f x + g x) (a + b) where
  nonneg := add_nonneg hf.nonneg hg.nonneg
  bound l x := by
    rw [iterDiff_add, add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf.bound l x) (hg.bound l x))

theorem sub (hf : Good p w f a) (hg : Good p w g b) :
    Good p w (fun x => f x - g x) (a + b) where
  nonneg := add_nonneg hf.nonneg hg.nonneg
  bound l x := by
    rw [iterDiff_sub, add_mul, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hf.bound l x) (hg.bound l x))

theorem const_mul (hf : Good p w f a) (c : ℝ) :
    Good p w (fun x => c * f x) (|c| * a) where
  nonneg := mul_nonneg (abs_nonneg c) hf.nonneg
  bound l x := by
    rw [iterDiff_const_mul, abs_mul, mul_assoc |c|, mul_assoc |c|]
    exact mul_le_mul_of_nonneg_left (hf.bound l x) (abs_nonneg c)


theorem translate (hf : Good p w f a) (hw : Weight p w) (u : G)
    {b : ℝ} (hb : 0 ≤ b) (hs : ∀ x, w (x + u) ≤ b * w x) :
    Good p w (fun x => f (x + u)) (a * b) where
  nonneg := mul_nonneg hf.nonneg hb
  bound l x := by
    rw [iterDiff_translate, mul_right_comm a b, mul_assoc]
    exact (hf.bound l _).trans (mul_le_mul_of_nonneg_left (hs x)
      (mul_nonneg hf.nonneg (tab_nonneg hw.price l)))

theorem shift (hf : Good p w f a) (hw : Weight p w) (u : G) :
    Good p w (fun x => f (x + u)) (a * exp (p u)) :=
  hf.translate hw u (Real.exp_pos _).le fun x => hw.shift x u

theorem step (hf : Good p w f a) (hp : ∀ u, 0 ≤ p u) (u : G) :
    Good p w (delta u f) (a * bill (p u)) where
  nonneg := mul_nonneg hf.nonneg (bill_nonneg (hp u))
  bound l x := by
    rw [mul_assoc a]
    exact hf.bound (u :: l) x

theorem mul (hf : Good p w f a) (hg : Good q v g b)
    (hw : Weight p w) (hv : Weight q v) :
    Good (fun u => p u + q u) (fun x => w x * v x) (fun x => f x * g x) (a * b) where
  nonneg := mul_nonneg hf.nonneg hg.nonneg
  bound l x := by
    induction l generalizing f g a b with

    | nil =>
      rw [iterDiff_nil, tab_nil, mul_one]
      rw [abs_mul, mul_mul_mul_comm]
      exact mul_le_mul (hf.eval x) (hg.eval x) (abs_nonneg _)
        (mul_nonneg hf.nonneg (hw.nonneg x))
    | cons u l ih =>
      have hd : delta u (fun x => f x * g x) = fun x =>
          delta u f x * g (x + u) + f x * delta u g x := by
        ext; simp only [delta]; ring
      rw [iterDiff_cons, hd, iterDiff_add, tab_cons]
      refine (abs_add_le _ _).trans ((add_le_add
        (ih (hf.step hw.price u) (hg.shift hv u))
        (ih hf (hg.step hv.price u))).trans ?_)
      rw [← add_mul, ← add_mul, ← mul_assoc (a * b) _ (tab ..)]
      apply mul_le_mul_of_nonneg_right _ ((hw.mul hv).nonneg x)
      apply mul_le_mul_of_nonneg_right _ (tab_nonneg (hw.mul hv).price l)
      change _ ≤ a * b * bill (p u + q u)
      have he : 1 ≤ exp (p u) := Real.one_le_exp (hw.price u)
      have hs : a * (b * bill (q u)) ≤ exp (p u) * (a * (b * bill (q u))) :=
        le_mul_of_one_le_left (mul_nonneg hf.nonneg (mul_nonneg hg.nonneg
          (bill_nonneg (hv.price u)))) he
      refine (add_le_add le_rfl hs).trans (le_of_eq ?_)
      simp only [bill, Real.exp_add]
      ring

theorem of_tendsto {ι : Type} {l : Filter ι} [l.NeBot] {F : ι → G → ℝ}
    (h : ∀ i, Good p w (F i) a)
    (ht : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Good p w f a where
  nonneg := (h (Classical.choice (Filter.nonempty_of_neBot l))).nonneg
  bound j x := le_of_tendsto (tendsto_iterDiff ht j x).abs
    (Eventually.of_forall fun i => (h i).bound j x)

theorem integral {ι : Type} [MeasurableSpace ι] {μ : Measure ι}
    {F : ι → G → ℝ} {C : ι → ℝ}
    (h : ∀ᵐ i ∂μ, Good p w (F i) (C i)) (hf : ∀ x, Integrable (fun i => F i x) μ)
    (hc : Integrable C μ) :
    Good p w (fun x => ∫ i, F i x ∂μ) (∫ i, C i ∂μ) where
  nonneg := integral_nonneg_of_ae (h.mono fun _ hi => hi.nonneg)
  bound l x := by
    rw [iterDiff_integral hf, ← integral_mul_const, ← integral_mul_const]
    exact (abs_integral_le_integral_abs).trans (integral_mono_ae
      (integrable_iterDiff hf l x).abs ((hc.mul_const _).mul_const _)
      (h.mono fun _ hi => hi.bound l x))

theorem continuous [TopologicalSpace G] [IsTopologicalAddGroup G]
    (h : Good p w f a) (hp : ∀ u, 0 ≤ p u)
    (hp0 : Tendsto p (𝓝 0) (𝓝 0)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_

  have hp' : Tendsto (fun y => p (y - x)) (𝓝 x) (𝓝 0) :=
    hp0.comp (by simpa only [sub_self, id_eq] using
      ((tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub_const x))
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun y => a * bill (p (y - x)) * w x) ?_ ?_
  · intro y
    simpa only [delta, add_sub_cancel, Real.dist_eq] using (h.step hp (y-x)).eval x
  · simpa only [zero_mul, mul_zero, bill] using
      ((hp'.mul hp'.rexp).const_mul a).mul_const (w x)

end Good

/-- A kernel suitable for the deconvolution expansion. -/
structure Kernel (p w : G → ℝ) : Prop extends Weight p w where
  good : Good p w w 1

namespace Kernel

theorem mul (hw : Kernel p w) (hv : Kernel q v) :
    Kernel (fun u => p u + q u) (fun x => w x * v x) where
  toWeight := hw.toWeight.mul hv.toWeight
  good := one_mul (1 : ℝ) ▸ hw.good.mul hv.good hw.toWeight hv.toWeight

theorem const (G : Type) [AddCommGroup G] {c : ℝ} (hc : 0 ≤ c) :
    Kernel (fun _ : G => (0 : ℝ)) (fun _ => c) where
  price _ := le_rfl
  nonneg _ := hc
  shift := by simp
  good := by
    refine ⟨zero_le_one, fun l x => ?_⟩
    cases l with
    | nil => simp [abs_of_nonneg hc]
    | cons u l =>
      have : delta u (fun _ => c) = (0 : G → ℝ) := funext fun _ => sub_self _
      rw [iterDiff_cons, this, iterDiff_zero, tab_cons]
      simp [bill]


theorem scale (hw : Kernel p w) {c : ℝ} (hc : 0 ≤ c) :
    Kernel p (fun x => w x * c) := by
  simpa only [add_zero] using hw.mul (const G hc)

theorem pow (hw : Kernel p w) (n : ℕ) :
    Kernel (fun u => n * p u) (fun x => w x ^ n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using const G zero_le_one
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hw

theorem prod {ι : Type} {P W : ι → G → ℝ} (h : ∀ i, Kernel (P i) (W i)) (s : Finset ι) :
    Kernel (fun u => ∑ i ∈ s, P i u) (fun x => ∏ i ∈ s, W i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact const G zero_le_one
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

theorem mono (hw : Kernel p w) (h : ∀ u, p u ≤ q u) : Kernel q w where
  price u := (hw.price u).trans (h u)
  nonneg := hw.nonneg
  shift x u := (hw.shift x u).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (h u)) (hw.nonneg x))
  good := ⟨zero_le_one, fun l x => (hw.good.bound l x).trans (by
    rw [one_mul, one_mul]
    exact mul_le_mul_of_nonneg_right (tab_mono hw.price h l) (hw.nonneg x))⟩


theorem comp (hw : Kernel p w) {H : Type} [AddCommGroup H] (t : H → G)
    (ht : ∀ x y, t (x + y) = t x + t y) :
    Kernel (fun u => p (t u)) (fun x => w (t x)) where
  price _ := hw.price _
  nonneg _ := hw.nonneg _
  shift x u := by simp only [ht]; exact hw.shift _ _
  good := by
    refine ⟨zero_le_one, fun l x => ?_⟩
    rw [iterDiff_comp _ ht]
    simpa only [tab, List.map_map, Function.comp_def] using hw.good.bound (l.map t) (t x)

theorem translate (hw : Kernel p w) (u : G) : Kernel p (fun x => w (x + u)) where
  price := hw.price
  nonneg _ := hw.nonneg _
  shift x v := by
    rw [add_right_comm]
    exact hw.shift _ _
  good := ⟨zero_le_one, fun l x => by rw [iterDiff_translate]; exact hw.good.bound _ _⟩

theorem of_tendsto {ι : Type} {l : Filter ι} [l.NeBot] {W : ι → G → ℝ}
    (h : ∀ i, Kernel p (W i)) (ht : ∀ x, Tendsto (fun i => W i x) l (𝓝 (w x))) :
    Kernel p w where
  price := (h (Classical.choice (Filter.nonempty_of_neBot l))).price
  nonneg x := ge_of_tendsto (ht x) (Eventually.of_forall fun i => (h i).nonneg x)
  shift x u := le_of_tendsto_of_tendsto' (ht _) ((ht x).const_mul _) fun i => (h i).shift x u
  good := ⟨zero_le_one, fun j x => le_of_tendsto_of_tendsto' (tendsto_iterDiff ht j x).abs
    ((ht x).const_mul _) fun i => (h i).good.bound j x⟩


theorem integral {ι : Type} [MeasurableSpace ι] {μ : Measure ι}
    {W : ι → G → ℝ} (hp : ∀ u, 0 ≤ p u) (h : ∀ i, Kernel p (W i))
    (hi : ∀ x, Integrable (fun i => W i x) μ) :
    Kernel p (fun x => ∫ i, W i x ∂μ) where
  price := hp
  nonneg x := integral_nonneg fun i => (h i).nonneg x
  shift x u := by
    rw [← integral_const_mul]
    exact integral_mono (hi _) ((hi x).const_mul _) fun i => (h i).shift x u
  good := by
    refine ⟨zero_le_one, fun l x => ?_⟩
    rw [iterDiff_integral hi, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono
      (integrable_iterDiff hi l x).abs ((hi x).const_mul _) fun i => (h i).good.bound l x)

end Kernel

end OAI.NumberTheory.Langlands.LatticeModifications.Width
