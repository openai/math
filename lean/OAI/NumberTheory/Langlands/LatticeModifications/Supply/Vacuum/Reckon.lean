module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum

/-!
# One-sided estimates in normalized units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


variable {I : Type} {U : UFrame I} {f g : I → ℝ} {x y : ℝ}

namespace AtMost

lemma mono (h : AtMost U f x) (e : x ≤ y) : AtMost U f y :=
  fun ε p => (h ε p).mono fun _ a => a.trans (add_le_add e le_rfl)

lemma of_le (h : AtMost U f x) (e : ∀ᶠ i in U.f, g i ≤ f i) : AtMost U g x :=
  fun ε p => (e.and (h ε p)).mono fun _ k => k.1.trans k.2

lemma of_tendsto (h : Tendsto f U.f (𝓝 x)) : AtMost U f x :=
  fun _ p => h.eventually (ge_mem_nhds (lt_add_of_pos_right _ p))

lemma add (h : AtMost U f x) (k : AtMost U g y) :
    AtMost U (fun i => f i + g i) (x+y) := by
  intro ε p
  filter_upwards [h _ (half_pos p),k _ (half_pos p)] with i h k
  linarith

end AtMost

/-- A variable normalization. -/
structure Wage (I : Type) where
  num : I → ℝ
  pos : ∀ i, 0 < num i

def Tab (U : UFrame I) (s : Wage I) (f : I → ℝ) (x : ℝ) :=
  AtMost U (fun i => f i / s.num i) x

namespace Tab
variable {s : Wage I}

lemma eventually (h : Tab U s f x) (e : x < y) :
    ∀ᶠ i in U.f, f i ≤ y*s.num i := by
  filter_upwards [h _ (sub_pos.mpr e)] with i h
  rw [add_sub_cancel] at h
  exact (div_le_iff₀ (s.pos i)).mp h

lemma make (h : ∀ᶠ i in U.f, f i ≤ x*s.num i) : Tab U s f x :=
  fun _ p => h.mono fun i hi =>
    ((div_le_iff₀ (s.pos i)).mpr hi).trans (le_add_of_nonneg_right p.le)

lemma zero : Tab U s (fun _ => 0) 0 := make (Eventually.of_forall fun _ => by simp)

lemma mono (h : Tab U s f x) (e : x ≤ y) : Tab U s f y := AtMost.mono h e

lemma of_le (h : Tab U s f x) (e : ∀ᶠ i in U.f, g i ≤ f i) : Tab U s g x :=
  AtMost.of_le h (e.mono fun i a => (div_le_div_iff_of_pos_right (s.pos i)).mpr a)

lemma of_norm {r : I → ℝ} (e : ∀ᶠ i in U.f, r i = s.num i)
    (h : AtMost U (fun i => f i / r i) x) : Tab U s f x :=
  h.of_le (e.mono fun _ a => by rw [a])

lemma add (h : Tab U s f x) (k : Tab U s g y) :
    Tab U s (fun i => f i + g i) (x+y) := by
  simp only [Tab,add_div]
  exact AtMost.add h k

lemma sum {J : Type*} {f : J → I → ℝ} {x : J → ℝ} (h : ∀ j, Tab U s (f j) (x j))
    (t : Finset J) : Tab U s (fun i => ∑ j ∈ t, f j i) (∑ j ∈ t, x j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert j t n ih => simp only [sum_insert n]; exact (h j).add ih

lemma count {J : Type*} [Fintype J] {f : J → I → ℝ} (h : ∀ j, Tab U s (f j) x) :
    Tab U s (fun i => ∑ j, f j i) (Fintype.card J * x) := by
  simpa using sum h univ

lemma repeat_n (h : Tab U s f x) (n : ℕ) :
    Tab U s (fun i => n * f i) (n*x) := by
  simpa using count (fun _ : Fin n => h)

lemma sub (h : Tab U s f x) (k : Tendsto (fun i => g i / s.num i) U.f (𝓝 y)) :
    Tab U s (fun i => f i - g i) (x-y) := by
  have n : Tab U s (fun i => -g i) (-y) :=
    AtMost.of_tendsto (by simpa only [neg_div] using k.neg)
  simpa only [sub_eq_add_neg] using h.add n

end Tab

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
