module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Algebra.Group.Indicator
import Mathlib.Data.Fintype.Pi

/-!
# Left-continuous finite step functions

`StepOn f s` means a finite set of cuts determines `f` on `s`; `Step f` means this globally.
The convention is **left-open right-closed** cells (and unbounded tails).
This file contains basic closure lemmas; see additional modules under
`OAI.NumberTheory.Langlands.StepFunctions`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open Set

/-- `x,y` in the same interval cut out by a set of breakpoints. -/
def SameCell (c : Set ℝ) (x y : ℝ) : Prop := ∀ t ∈ c, x ≤ t ↔ y ≤ t

lemma SameCell.mono {c d : Set ℝ} {x y : ℝ} (h : SameCell c x y) (h' : d ⊆ c) :
    SameCell d x y := fun t ht => h t (h' ht)

/-- On `s`, `f` is constant on each of the left-open right-closed intervals
cut out by a finite set of breakpoints. -/
def StepOn {α : Type*} (f : ℝ → α) (s : Set ℝ) : Prop :=
  ∃ c : Set ℝ, c.Finite ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → SameCell c x y → f x = f y

/-- Globally step. -/
abbrev Step {α : Type*} (f : ℝ → α) : Prop := StepOn f univ

namespace StepOn

variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β} {s t : Set ℝ}

lemma mono (hf : StepOn f s) (h : t ⊆ s) : StepOn f t := by
  obtain ⟨c, hc, h'⟩ := hf
  exact ⟨c, hc, fun _ hx _ hy => h' (h hx) (h hy)⟩

lemma stepOn (hf : Step f) : StepOn f s := hf.mono (subset_univ s)

/-- Convenient composition variant when only the values on `s` matter (e.g.,
if composition would be ill-typed off `s`). -/
lemma of_fiber (hf : StepOn f s) (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) :
    StepOn g s := by
  obtain ⟨c, hc, h'⟩ := hf
  exact ⟨c, hc, fun x hx y hy hxy => h x hx y hy (h' hx hy hxy)⟩

lemma congr (hf : StepOn f s) {f' : ℝ → α} (h : EqOn f f' s) : StepOn f' s :=
  hf.of_fiber fun _ hx _ hy hxy => (h hx).symm.trans (hxy.trans (h hy))

lemma map (hf : StepOn f s) (φ : α → β) : StepOn (fun x => φ (f x)) s :=
  hf.of_fiber fun _ _ _ _ => congrArg φ

lemma map₂ (hf : StepOn f s) (hg : StepOn g s) (φ : α → β → γ) :
    StepOn (fun x => φ (f x) (g x)) s := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨d, hd, h'⟩ := hg
  refine ⟨c ∪ d, hc.union hd, fun x hx y hy hxy => ?_⟩
  dsimp only
  rw [h hx hy (hxy.mono subset_union_left), h' hx hy (hxy.mono subset_union_right)]

lemma pair (hf : StepOn f s) (hg : StepOn g s) : StepOn (fun x => (f x, g x)) s :=
  hf.map₂ hg Prod.mk

lemma pi {ι : Type*} [Finite ι] {A : ι → Type*} {F : ℝ → (i : ι) → A i}
    (h : ∀ i, StepOn (fun x => F x i) s) : StepOn F s := by
  choose c hc hc' using h
  refine ⟨⋃ i, c i, finite_iUnion hc, fun x hx y hy hxy => funext fun i => ?_⟩
  exact hc' i hx hy (hxy.mono (subset_iUnion c i))

lemma constant (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y) : StepOn f s :=
  ⟨∅, finite_empty, fun x hx y hy _ => h x hx y hy⟩

lemma empty : StepOn f ∅ := constant fun _ hx => hx.elim

lemma const (a : α) : StepOn (fun _ => a) s := constant fun _ _ _ _ => rfl

/-- Verify step on a set by splitting it along a step predicate. -/
lemma split (ht : StepOn (fun x => x ∈ t) s) (h₁ : StepOn f (s ∩ t)) (h₂ : StepOn f (s \ t)) :
    StepOn f s := by
  obtain ⟨c, hc, h⟩ := ht
  obtain ⟨d, hd, h'⟩ := h₁
  obtain ⟨e, he, h''⟩ := h₂
  refine ⟨c ∪ (d ∪ e), hc.union (hd.union he), fun x hx y hy hxy => ?_⟩
  have htt := Iff.of_eq (h hx hy (hxy.mono subset_union_left))
  replace hxy := hxy.mono subset_union_right
  by_cases hxt : x ∈ t
  · exact h' ⟨hx, hxt⟩ ⟨hy, htt.mp hxt⟩ (hxy.mono subset_union_left)
  · exact h'' ⟨hx, hxt⟩ ⟨hy, htt.not.mp hxt⟩ (hxy.mono subset_union_right)

lemma piecewise (ht : StepOn (fun x => x ∈ t) s) [DecidablePred (· ∈ t)] {f' : ℝ → α}
    (hf : StepOn f (s ∩ t)) (hf' : StepOn f' (s \ t)) : StepOn (t.piecewise f f') s :=
  ht.split (hf.congr fun _ hx => (piecewise_eq_of_mem _ _ _ hx.2).symm)
    (hf'.congr fun _ hx => (piecewise_eq_of_notMem _ _ _ hx.2).symm)

lemma indicator [Zero α] (ht : StepOn (fun x => x ∈ t) s) (hf : StepOn f (s ∩ t)) :
    StepOn (t.indicator f) s :=
  ht.split (hf.congr fun _ hx => (indicator_of_mem hx.2 _).symm)
    ((const (0 : α)).congr fun _ hx => (indicator_of_notMem hx.2 _).symm)

lemma mem_Iic (a : ℝ) : StepOn (fun x => x ∈ Iic a) s :=
  ⟨{a}, finite_singleton a, fun _ _ _ _ h => propext (h a rfl)⟩

lemma mem_Ioi (a : ℝ) : StepOn (fun x => x ∈ Ioi a) s := by
  simp only [Set.mem_Ioi, lt_iff_not_ge]
  exact (mem_Iic a).map Not

lemma mem_Ioc (a b : ℝ) : StepOn (fun x => x ∈ Ioc a b) s :=
  (mem_Ioi a).map₂ (mem_Iic b) And

lemma finite_image (hf : StepOn f s) : (f '' s).Finite := by
  obtain ⟨c, hc, hf⟩ := hf
  choose r hr hr' using (fun z : f '' s => z.property)
  have := hc.fintype
  refine Finite.of_injective (fun z (t : c) => decide (r z ≤ (t : ℝ))) ?_
  intro z z' h
  apply Subtype.ext
  rw [← hr', ← hr']
  exact hf (hr z) (hr z') (fun t ht => by simpa using congrFun h ⟨t, ht⟩)

lemma finite_range (hf : Step f) : (range f).Finite := (image_univ (f := f)) ▸ hf.finite_image

lemma comp (hf : StepOn f t) {g : ℝ → ℝ} (hs : MapsTo g s t)
    (hg : ∀ a : ℝ, StepOn (fun x => g x ≤ a) s) : StepOn (fun x => f (g x)) s := by
  obtain ⟨c, hc, hf⟩ := hf
  have := hc.fintype
  refine (pi (F := fun x (a : c) => g x ≤ a) (fun a => hg a)).of_fiber ?_
  intro x hx y hy h
  exact hf (hs hx) (hs hy) (fun a ha => Iff.of_eq (congrFun h ⟨a, ha⟩))

end StepOn

namespace Step

variable {α : Type*} {s : Set ℝ}

lemma const (a : α) : Step (fun _ => a) := StepOn.const a

lemma mem_Iic (a : ℝ) : Step (fun x => x ∈ Iic a) := StepOn.mem_Iic a
lemma mem_Ioi (a : ℝ) : Step (fun x => x ∈ Ioi a) := StepOn.mem_Ioi a
lemma mem_Ioc (a b : ℝ) : Step (fun x => x ∈ Ioc a b) := StepOn.mem_Ioc a b

lemma extend_indicator [Zero α] {f : ℝ → α} (hs : Step (fun x => x ∈ s)) (hf : StepOn f s) :
    Step (s.indicator f) := hs.indicator (hf.mono inter_subset_right)

end Step

end OAI.NumberTheory.Langlands
