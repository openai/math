module

public import OAI.NumberTheory.RankCircuits.Window.Random

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


/-- Mean obtained exactly by averaging finitely many translates. -/
inductive ShiftMean : (ℝ → ℝ) → ℝ → Prop
  | const (c) : ShiftMean (fun _ => c) c
  | step {f c} (d : ℝ) : ShiftMean (fun t => (f t + f (t+d)) / 2) c → ShiftMean f c

namespace ShiftMean

variable {f g : ℝ → ℝ} {c b : ℝ}

lemma of_eq (h : ∀ t, f t = c) : ShiftMean f c := by
  rw [show f = (fun _ => c) by ext; apply h]
  exact const c

lemma of_step (d : ℝ) (h : ∀ t, (f t + f (t+d))/2 = c) : ShiftMean f c :=
  step d (of_eq h)

lemma congr (h : ShiftMean f c) (he : ∀ t, g t = f t) : ShiftMean g c := funext he ▸ h

lemma le (h : ShiftMean f c) (hb : ∀ t, f t ≤ b) : c ≤ b := by
  induction h with
  | const => exact hb 0
  | step d _ ih => exact ih (fun t => by linarith [hb t, hb (t+d)])

lemma affine (h : ShiftMean f c) (a z : ℝ) :
    ShiftMean (fun t => z + a * f t) (z+a*c) := by
  induction h with
  | const => exact const _
  | step d _ ih => exact step d (ih.congr (by intro; ring))

lemma avg (h : ShiftMean f c) (d : ℝ) :
    ShiftMean (fun t => (f t + f (t+d))/2) c := by
  induction h with
  | const => exact of_eq (by intro; ring)
  | step e _ ih =>
      exact step e (ih.congr (by intro t; rw [add_right_comm t e d]; ring))

lemma add (h : ShiftMean f c) (k : ShiftMean g b) :
    ShiftMean (fun t => f t + g t) (c+b) := by
  induction h generalizing g with
  | const z => simpa using k.affine 1 z
  | step d _ ih => exact step d ((ih (k.avg d)).congr (by intro; ring))

lemma mul (h : ShiftMean f c) (a : ℝ) : ShiftMean (fun t => a * f t) (a*c) := by
  simpa using h.affine a 0

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, ShiftMean (f i) (c i)) :
    ShiftMean (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end ShiftMean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean over a pair and translation parameter. -/
structure TwinMean (μ : Measure Ω) (f : ℝ → Ω × Ω → ℝ) (c : ℝ) : Prop where
  int : ∀ t, Integrable (f t) (μ.prod μ)
  mean : ShiftMean (fun t => ∫ a, f t a ∂μ.prod μ) c

namespace TwinMean

variable {μ : Measure Ω} {f g : ℝ → Ω × Ω → ℝ} {c b : ℝ}

lemma const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) : TwinMean μ (fun _ _ => c) c :=
  ⟨fun _ => integrable_const _, ShiftMean.of_eq (by simp)⟩

lemma add (h : TwinMean μ f c) (k : TwinMean μ g b) :
    TwinMean μ (fun t a => f t a + g t a) (c+b) :=
  ⟨fun t => (h.int t).add (k.int t),
    (h.mean.add k.mean).congr (fun _ => integral_add (h.int _) (k.int _))⟩

lemma mul (h : TwinMean μ f c) (w : ℝ) :
    TwinMean μ (fun t a => w * f t a) (w*c) :=
  ⟨fun t => (h.int t).const_mul _, (h.mean.mul w).congr (fun _ => integral_const_mul ..)⟩

lemma sub (h : TwinMean μ f c) (k : TwinMean μ g b) :
    TwinMean μ (fun t a => f t a - g t a) (c-b) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

lemma swap [SFinite μ] (h : TwinMean μ f c) :
    TwinMean μ (fun t a => f t a.swap) c :=
  let mp : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := ⟨by fun_prop, Measure.prod_swap⟩
  ⟨fun t => mp.integrable_comp_of_integrable (h.int t),
    h.mean.congr (fun t => int_map mp (f t) (h.int t).aestronglyMeasurable)⟩

variable {ι : Type*} {s : Finset ι} {F : ι → ℝ → Ω × Ω → ℝ} {C : ι → ℝ}

lemma sum (h : ∀ i ∈ s, TwinMean μ (F i) (C i)) :
    TwinMean μ (fun t a => ∑ i ∈ s, F i t a) (∑ i ∈ s, C i) :=
  ⟨fun t => integrable_finsetSum _ (fun i hi => (h i hi).int t),
    (ShiftMean.sum (fun i hi => (h i hi).mean)).congr
      (fun t => integral_finsetSum _ (fun i hi => (h i hi).int t))⟩

lemma random [IsProbabilityMeasure μ] {α : Type*} [Fintype α]
    (u v : ι → α) (hne : ∀ i ∈ s, u i ≠ v i)
    (h : ∀ i ∈ s, TwinMean μ (F i) (C i))
    (hb : ∀ t (a : α → Ω), ∑ i ∈ s, F i t (a (u i), a (v i)) ≤ b) :
    ∑ i ∈ s, C i ≤ b :=
  (ShiftMean.sum (fun i hi => (h i hi).mean)).le
    (fun t => random_pairs (fun _ => μ) s u v hne (fun i => F i t)
      (fun i hi => (h i hi).int t) (hb t))

end TwinMean

end OAI.NumberTheory.RankCircuits.Window
