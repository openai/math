module

import OAI.Combinatorics.Langlands.GapSup
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tail

/-!
# Cut nozzles: passing costs through the powered diagonal
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open Combinatorics.Langlands

open Filter Set
open scoped Topology

set_option autoImplicit false

open Crystal.Singer
open Depths (Killed)

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] {X Y Z : C}

/-- A map of cuts suitable for relaying tags. -/
structure Nozzle (r : ℝ) (f : Sb X → Sb Y) : Prop where
  bot : f ⊥ = ⊥
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  lower (t x) : f (tail t x) = tail t (f x)
  gap_le (x y) : gap (f x) (f y) ≤ r * gap x y

namespace Nozzle
variable {r : ℝ} {f : Sb X → Sb Y} (h : Nozzle r f)

lemma push (g : Mor X Y) : Nozzle 1 g.push where
  bot := g.push_bot
  sup := g.push_sup
  lower t x := (tail_push g t x).symm
  gap_le x y := by rw [one_mul]; exact g.gap_push ..

include h

lemma pre (hr : 0 ≤ r) (g : Mor Z X) : Nozzle r (fun x => f (g.push x)) where
  bot := by rw [g.push_bot, h.bot]
  sup _ _ := by rw [g.push_sup, h.sup]
  lower _ _ := by rw [← tail_push, h.lower]
  gap_le _ _ := (h.gap_le ..).trans <| mul_le_mul_of_nonneg_left (g.gap_push ..) hr

lemma mono : Monotone f :=
  fun _ _ e => sup_eq_right.mp (by rw [← h.sup, sup_eq_right.mpr e])

lemma killed {t : ℝ} {x : Sb X} (e : Killed t x.obj) : Killed t (f x).obj := by
  rw [killed_iff_tail, ← h.lower, killed_iff_tail.mp e, h.bot]


lemma fsup {ι : Type*} (s : Finset ι) (g : ι → Sb X) :
    f (s.sup g) = s.sup (fun i => f (g i)) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sup_empty, Finset.sup_empty, h.bot]
  | insert _ _ _ ih => rw [Finset.sup_insert, h.sup, ih, Finset.sup_insert]

end Nozzle

variable [(len C).DepthBounded]

lemma crown_le_iff (x : Sb X) (w : ℝ) :
    crown x ≤ w ↔ ∀ t, gap x (tail t x) ≤ max t 0 * w := by
  simp only [gap_tail]; exact (len C).profile_zero_le_iff ..

lemma head_le_iff (x y : Sb X) (w : ℝ) :
    crown (y.proj.push x) ≤ w ↔ ∀ t, gap x (y ⊔ tail t x) ≤ max t 0 * w := by
  simp only [crown_le_iff, gap_tail, h_proj]

namespace Nozzle
variable {r : ℝ} {f : Sb X → Sb Y} (h : Nozzle r f) (hr : 0 ≤ r)
include h hr

lemma cap (x : Sb X) : crown (f x) ≤ r * crown x := by
  rw [crown_le_iff]
  intro t
  rw [← h.lower, mul_left_comm]
  exact (h.gap_le ..).trans <|
    mul_le_mul_of_nonneg_left ((crown_le_iff ..).mp le_rfl _) hr

lemma head (x y : Sb X) :
    crown ((f y).proj.push (f x)) ≤ r * crown (y.proj.push x) := by
  rw [head_le_iff]
  intro t
  rw [← h.lower, ← h.sup, mul_left_comm]
  exact (h.gap_le ..).trans <|
    mul_le_mul_of_nonneg_left ((head_le_iff ..).mp le_rfl _) hr


lemma box {κ : Type} (b : Box κ) (T : (κ → ℝ) → Sb X) :
    b.cap (fun s => f (T s)) ≤ r * b.cap T := by
  have e : f (b.posts T) = b.posts (fun s => f (T s)) := h.fsup ..
  rw [Box.cap, Box.cap, ← e]
  exact h.head hr ..

end Nozzle

lemma head_sup {ι : Type*} (s : Finset ι) (x y : ι → Sb X) :
    crown ((s.sup y).proj.push (s.sup x)) ≤ ∑ i ∈ s, crown ((y i).proj.push (x i)) := by
  rw [head_le_iff]
  intro t
  rw [tail_finset_sup, ← Finset.sup_sup, Finset.mul_sum]
  exact (gap_sup ..).trans <| Finset.sum_le_sum fun _ _ =>
    (head_le_iff ..).mp le_rfl t

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
