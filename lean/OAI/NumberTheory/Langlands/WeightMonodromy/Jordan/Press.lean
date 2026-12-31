module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Scan
public import OAI.NumberTheory.Langlands.HideBook
import Mathlib.Tactic.LinearCombination

/-!
# Page representations

A press chooses a page at each tag. Points in a tube represented on it
up to Near can be manipulated additively using the score coordinates.
The only budget condition is bounded energy relative to total alphabet
entropy (e.g., bounded coordinates).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

structure Press (P : Paper) (I : Tags) where
  D : ∀ n, I n → Type
  [fin : ∀ n i, Fintype (D n i)]
  page : ∀ n i, Page (P.Ω n) (D n i)

attribute [instance] Press.fin

namespace Press

variable {P : Paper} {I : Tags} (p : Press P I)

abbrev Coords := ∀ n i, p.D n i → ℝ

abbrev Window := ∀ n i, Set (p.D n i)

def mark (s : p.Window) : p.Coords := fun n i => (s n i).indicator 1

theorem mark_union_add (s t : p.Window) :
    p.mark (s ⊔ t) + p.mark (s ⊓ t) = p.mark s + p.mark t := by
  funext n i d
  let f : p.D n i → ℝ := 1
  change (s n i ∪ t n i).indicator f d + (s n i ∩ t n i).indicator f d =
    (s n i).indicator f d + (t n i).indicator f d
  by_cases hs : d ∈ s n i <;> by_cases ht : d ∈ t n i <;>
    simp [Set.indicator, hs, ht]

def ink (u : p.Coords) : Ink P I := fun n i => (p.page n i).point (u n i)

def read (s : p.Window) : Read P I := fun n i => (p.page n i).read (s n i)

theorem ink_mark (s : p.Window) : p.ink (p.mark s) = lit (p.read s) :=
  funext fun _ => funext fun _ => Page.point_indicator ..

theorem ink_mark_sub (s : p.Window) :
    p.ink (p.mark s - 1) = dark (p.read s) :=
  funext fun _ => funext fun _ => Page.point_indicator_sub_one ..

theorem read_mono : Monotone p.read :=
  fun _ _ h n i => (p.page n i).read_mono (h n i)

variable {p} {u v : p.Coords}

theorem budget_add (hu : Budgeted (p.ink u)) (hv : Budgeted (p.ink v)) :
    Budgeted (p.ink (u+v)) := by
  obtain ⟨a, hu⟩ := hu
  obtain ⟨b, hv⟩ := hv
  refine ⟨2*a + 2*b, fun n i => ?_⟩
  specialize hu n i
  specialize hv n i
  simp only [ink, Pi.add_apply, Page.energy_point] at hu hv ⊢
  have h := (p.page n i).dot_self_nonneg (u n i - v n i)
  simp only [Page.dot_sub_left, Page.dot_sub_right] at h
  simp only [Page.dot_add_left, Page.dot_add_right]
  linear_combination h + 2*hu + 2*hv

theorem budget_smul (hu : Budgeted (p.ink u)) (k : ℕ) :
    Budgeted (p.ink (k • u)) := by
  obtain ⟨a, hu⟩ := hu
  refine ⟨k^2 * a, fun n i => ?_⟩
  rw [ink, Pi.smul_apply, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ,
    Page.point_smul _ _ (Nat.cast_nonneg _), BookPoint.energy_scale _ (Nat.cast_nonneg _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu n i) (sq_nonneg _)

variable {T V : Tube.{0}}

variable (p) in
/-- A point represented on this press. -/
structure Has (S : Sheet T P I) (x : Pt T) (u : p.Coords) : Prop where
  budget : Budgeted (p.ink u)
  near : Near x (S.ev (p.ink u))

variable {S : Sheet T P I} {x y : Pt T}

theorem has_of_eq {r : Ink P I} (h : p.ink u = r) (hb : Budgeted r) (hx : Near x (S.ev r)) :
    p.Has S x u :=
  ⟨by rwa [h], by rwa [h]⟩

theorem has_lit {s : p.Window} (hx : Near x (S.ev (lit (p.read s)))) :
    p.Has S x (p.mark s) := has_of_eq (p.ink_mark _) (budget_lit _) hx

theorem has_dark {s : p.Window} (hx : Near x (S.ev (dark (p.read s)))) :
    p.Has S x (p.mark s - 1) := has_of_eq (p.ink_mark_sub _) (budget_dark _) hx

namespace Has

theorem of_near (hy : p.Has S y u) (h : Near x y) : p.Has S x u :=
  ⟨hy.budget, h.trans hy.near⟩

theorem add (hx : p.Has S x u) (hy : p.Has S y v) : p.Has S (x+y) (u+v) :=
  ⟨budget_add hx.budget hy.budget,
    (hx.near.add hy.near).trans (S.near_add hx.budget hy.budget
      (budget_add hx.budget hy.budget) (fun _ _ m => (m.book.map_point_add ..).symm))⟩

theorem smul (hx : p.Has S x u) (k : ℕ) : p.Has S (k • x) (k • u) := by
  have hb := budget_smul hx.budget k
  refine ⟨hb, (hx.near.smul k).trans (S.near_smul k hx.budget hb ?_)⟩
  intro n i m
  rw [ink, ink, Pi.smul_apply, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ,
    Book.map_point_smul _ _ _ (Nat.cast_nonneg _)]

theorem same (hx : p.Has S x u) (hy : p.Has S y u) : Near x y :=
  hx.near.trans hy.near.symm

theorem compare (hx : p.Has S x u) (hy : p.Has S y v) (h : u = v) : Near x y :=
  same hx (h.symm ▸ hy)

theorem copy (hx : p.Has S x u) {D : Sheet V P I} {g : Beam T V} {z : Pt V}
    (hz : p.Has D z u) (h : S.Copies g D) : Near (g x) z :=
  (hx.near.map g).trans ((h hx.budget).trans hz.near.symm)

end Has
end Press

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

/-!
# Adapted pages

Two finite chains of good bodies can be jointly depicted on a press: visible
windows giving cheap hiding, hence good representations of the positive
and negative points. Also intersections/unions read joins/meets.
-/


namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Combinatorics.Langlands

variable {P : Pad} {I : Tags}

namespace Press

def Depicts (p : Press P.paper I) (s : p.Window) (A : Pack P I) : Prop :=
  Hides (p.read s) A

namespace Depicts

variable {p : Press P.paper I} {s t : p.Window} {A B : Pack P I}

theorem hides (h : p.Depicts s A) : Hides (p.read s) A := h

theorem trans (h : p.Depicts s A) (k : Similar A B) : p.Depicts s B :=
  h.hides.trans k

variable {T : Tube.{0}}

theorem pos (h : p.Depicts s A) (S : Sheet T P.paper I) :
    p.Has S (S.pos A) (p.mark s) := has_lit (h.hides.pos S)

theorem neg (h : p.Depicts s A) (S : Sheet T P.paper I) :
    p.Has S (S.neg A) (p.mark s - 1) := has_dark (h.hides.neg S)

theorem add (h : p.Depicts s A) (k : p.Depicts t B) :
    p.Depicts (s ⊓ t) (A+B) := by
  refine ((h.hides.cost.add k.hides.cost).mul 26).of_le (fun n i => ?_)
  rw [copies, Pi.add_apply, Pi.add_apply, Body.copies_add]
  exact Page.hideCost_inter_le ..

theorem meet (h : p.Depicts s A) (k : p.Depicts t B) :
    p.Depicts (s ⊔ t) (meet A B) := by
  refine ((h.hides.cost.add k.hides.cost).mul 26).of_le (fun n i => ?_)
  rw [copies, Jordan.meet, Body.copies_meet]
  exact Page.hideCost_union_le ..

end Depicts
end Press

private theorem common_cost (s : Set (Pack P I)) (hs : s.Finite) (h : ∀ A ∈ s, Good A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A ∈ s, ∀ n i, (copies A n i).err ≤ C * P.total.cost n := by
  have : Finite s := hs
  choose c _ hc using fun A : s => (h A.val A.property).cheap_copies
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 C, le_max_left .., fun A ha n i => (hc ⟨A,ha⟩ n i).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    ((hC (Set.mem_range_self _)).trans (le_max_right ..)) (P.total.nonneg n)

theorem adapt (s t : Set (Pack P I)) (hs : s.Finite) (ht : t.Finite)
    (cs : IsChain (· ≤ ·) s) (ct : IsChain (· ≤ ·) t) (good : ∀ A ∈ s ∪ t, Good A) :
    ∃ (p : Press P.paper I) (vis : Pack P I → p.Window),
      Antitone vis ∧
      (∀ A ∈ s ∪ t, p.Depicts (vis A) A) ∧
      (∀ R : Subpack P I, pack R ∈ s → p.read (vis (pack R)) = sense R) := by
  obtain ⟨C, hC, cost⟩ := common_cost _ (hs.union ht) good
  let f (n : ℕ) (i : I n) (A : Pack P I) := copies A n i
  have fm n i : Monotone (f n i) :=
    fun _ _ h => Body.copies_mono _ (h n i)
  have chain {q : Set (Pack P I)} (cq : IsChain (· ≤ ·) q) (n : ℕ) (i : I n) :
      IsChain (· ≤ ·) (f n i '' q) := by
    rintro _ ⟨A, ha, rfl⟩ _ ⟨B, hb, rfl⟩ _
    exact (cq.total ha hb).imp (fun h => fm n i h) (fun h => fm n i h)
  have digits n : digitLoss (P.paper.Ω n) ≤ C * P.total.cost n :=
    (P.digit_total n).trans (le_mul_of_one_le_left (P.total.nonneg n) hC)
  have err n i : ∀ A ∈ f n i '' s ∪ f n i '' t, A.err ≤ C * P.total.cost n := by
    rw [← Set.image_union]
    rintro _ ⟨A, ha, rfl⟩
    exact cost A ha n i
  choose D fin page hid mono _ _ good exactR using fun n i =>
    P.pages (chain cs n i) (chain ct n i) (digits n) (err n i)
  let p : Press P.paper I := { D, fin, page }
  refine ⟨p, fun A n i => (hid n i (f n i A))ᶜ, ?_, ?_, ?_⟩
  · exact fun _ _ h n i => Set.compl_subset_compl.mpr (mono n i (fm n i h))
  · intro A ha
    have hC0 := zero_le_one.trans hC
    refine ⟨packConst (s.ncard + t.ncard) * C, mul_nonneg (packConst_pos _).le hC0,
      fun n i => ?_⟩
    have hf : f n i A ∈ f n i '' s ∪ f n i '' t := by
      rw [← Set.image_union]; exact Set.mem_image_of_mem _ ha
    rw [mul_assoc]
    refine (good n i _ hf).trans (mul_le_mul_of_nonneg_right (packConst_mono ?_)
      (mul_nonneg hC0 (P.total.nonneg n)))
    exact Nat.add_le_add (Set.ncard_image_le hs) (Set.ncard_image_le ht)
  · intro R hr
    funext n i
    rw [sense_coset]
    exact exactR n i (kernel R n i) ⟨pack R, hr, rfl⟩

theorem adapt_four {A B C D E : Pack P I}
    (ha : Good A) (hb : Good B) (hc : Good C) (hd : Good D) (he : Good E)
    (ab : A ≤ B) (bc : B ≤ C) (cd : C ≤ D) :
    ∃ (p : Press P.paper I) (a b c d e : p.Window),
      p.Depicts a A ∧ p.Depicts b B ∧ p.Depicts c C ∧ p.Depicts d D ∧ p.Depicts e E := by
  have h : IsChain (· ≤ ·) ({A,B,C,D} : Set (Pack P I)) := by
    refine ((IsChain.singleton.insert ?_).insert ?_).insert ?_
    all_goals simp [ab, bc, cd, ab.trans bc, bc.trans cd, ab.trans (bc.trans cd)]
  obtain ⟨p, vis, _, w, _⟩ := adapt {A,B,C,D} {E} (by simp) (by simp) h IsChain.singleton
    (by simp [ha, hb, hc, hd, he])
  exact ⟨p, _, _, _, _, _, w A (by simp), w B (by simp), w C (by simp), w D (by simp), w E (by simp)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
