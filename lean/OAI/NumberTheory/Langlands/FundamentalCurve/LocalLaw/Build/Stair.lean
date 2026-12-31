module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.FlagClip
public import OAI.NumberTheory.Langlands.IndepPair

/-!
# Staircases

Cylinder paddings and action on rectangles. A chain in the passive
lattice lets us assemble a decreasing family of cuts (or flags) on the
active side into one element on the product side. The operation is a
lattice hom, preserves the corresponding averaged gap, intertwines old
operators, and at flag level also intertwines shifts and blends.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter hiding map_top map_bot
open Finset MeasureTheory
variable {A B C : Ground}

/-- The passive chain ends in top, after a finite number of steps.
We use ℕ-indexed inputs (ignore the tail). -/
structure Stair (A B C : Ground) where
  pair : IndepPair A.L B.L C.L
  shelf : ℕ → B.L
  n : ℕ
  mono : Monotone shelf
  top : shelf n = ⊤

namespace Stair

variable (s : Stair A B C)

include s in
theorem vol : C.vol = A.vol * B.vol := s.pair.rk_top

/-- Portion through index j. -/
def part (x : ℕ → A.L) (j : ℕ) : C.L :=
  (range (j+1)).sup fun i => s.pair.rect (x i) (s.shelf i)

theorem part_le {x j z} : s.part x j ≤ z ↔ ∀ i, i ≤ j → s.pair.rect (x i) (s.shelf i) ≤ z := by
  simp [part]

theorem last (x j) : s.pair.rect (x j) (s.shelf j) ≤ s.part x j :=
  s.part_le.mp le_rfl _ le_rfl

theorem part_succ (x j) :
    s.part x (j+1) = s.pair.rect (x (j+1)) (s.shelf (j+1)) ⊔ s.part x j := by
  rw [part, range_add_one,sup_insert]; rfl


def mass : ℕ → ℝ
  | 0 => rk (s.shelf 0)
  | i+1 => rk (s.shelf (i+1)) - rk (s.shelf i)

theorem mass_nonneg : ∀ i, 0 ≤ s.mass i
  | 0 => rk_nonneg _
  | _+1 => sub_nonneg.mpr (rk_mono (s.mono (Nat.le_succ _)))

theorem mass_part (j : ℕ) : ∑ i ∈ range (j+1), s.mass i = rk (s.shelf j) := by
  induction j with
  | zero => simp [mass]
  | succ j ih => rw [sum_range_succ,ih,mass]; ring

theorem part_rank {x} (hx : Antitone x) (j : ℕ) :
    rk (s.part x j) = ∑ i ∈ range (j+1), s.mass i * rk (x i) := by
  induction j with
  | zero => simp [mass,part,mul_comm]
  | succ j ih =>
    have p : s.part x j ≤ s.pair.right (s.shelf j) :=
      s.part_le.mpr fun i hi => inf_le_right.trans (OrderHomClass.monotone _ (s.mono hi))
    have e : s.pair.rect (x (j+1)) (s.shelf (j+1)) ⊓ s.part x j =
        s.pair.rect (x (j+1)) (s.shelf j) :=
      le_antisymm
        (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans p))
        (le_inf (s.pair.rect_mono le_rfl (s.mono (Nat.le_succ j)))
          ((s.pair.rect_mono (hx (Nat.le_succ j)) le_rfl).trans (s.last x j)))
    have h := rk_sup_add_rk_inf (s.pair.rect (x (j+1)) (s.shelf (j+1))) (s.part x j)

    rw [e,IndepPair.rk_rect,IndepPair.rk_rect,← part_succ] at h
    rw [sum_range_succ, ← ih,mass]
    linarith only [h]

def stack (x) := s.part x s.n

theorem stack_le {x z} : s.stack x ≤ z ↔ ∀ i, i ≤ s.n → s.pair.rect (x i) (s.shelf i) ≤ z :=
  s.part_le

theorem rect_stack (x i) (h : i ≤ s.n) :
    s.pair.rect (x i) (s.shelf i) ≤ s.stack x :=
  s.stack_le.mp le_rfl i h

theorem stack_mono {x y} (h : ∀ i, i ≤ s.n → x i ≤ y i) : s.stack x ≤ s.stack y :=
  s.stack_le.mpr fun i hi => (s.pair.rect_mono (h i hi) le_rfl).trans (s.rect_stack y i hi)

theorem stack_const (x) : s.stack (fun _ => x) = s.pair.left x := by
  apply le_antisymm (s.stack_le.mpr fun _ _ => inf_le_left)
  simpa only [s.top,IndepPair.rect_top] using s.rect_stack (fun _ => x) _ le_rfl

theorem stack_rank {x} (h : Antitone x) :
    rk (s.stack x) = ∑ i ∈ range (s.n+1), s.mass i * rk (x i) :=
  s.part_rank h s.n

theorem stack_sup (x y) : s.stack (fun i => x i ⊔ y i) = s.stack x ⊔ s.stack y := by
  apply le_antisymm _ (sup_le (s.stack_mono fun _ _ => le_sup_left)
    (s.stack_mono fun _ _ => le_sup_right))
  refine s.stack_le.mpr fun i hi => ?_
  rw [IndepPair.sup_rect]
  exact sup_le_sup (s.rect_stack x i hi) (s.rect_stack y i hi)


theorem stack_gap {x y} (hx : Antitone x) (hy : Antitone y) :
    gap (s.stack x) (s.stack y) = ∑ i ∈ range (s.n+1), s.mass i * gap (x i) (y i) := by
  simp_rw [gap_eq]
  rw [← stack_sup,stack_rank _ (fun _ _ h => sup_le_sup (hx h) (hy h)), stack_rank _ hy,
    ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (mul_sub ..).symm

theorem stack_inf {x y} (hx : Antitone x) (hy : Antitone y) :
    s.stack (fun i => x i ⊓ y i) = s.stack x ⊓ s.stack y := by
  refine eq_of_le_of_rk_ge (le_inf (s.stack_mono fun _ _ => inf_le_left)
    (s.stack_mono fun _ _ => inf_le_right)) ?_
  have h := s.stack_gap hx hy
  unfold gap at h
  simp_rw [mul_sub,sum_sub_distrib,← s.stack_rank hx] at h
  rw [stack_rank _ (fun _ _ k => inf_le_inf (hx k) (hy k))]
  linarith only [h]

/-- Match an old and padded test on cylinders. -/
structure Link (F : RMap A.L) (G : RMap C.L) : Prop where
  img (x) : s.pair.left (F.img x) = G.img (s.pair.left x)
  pre (x) : s.pair.left (F.pre x) = G.pre (s.pair.left x)

variable {s} {F : RMap A.L} {G : RMap C.L}

theorem Link.kernel (h : s.Link F G) :
    s.stack (fun _ => F.pre ⊥) = G.pre ⊥ := by rw [stack_const,h.pre, map_bot]


theorem Link.stack_img (h : s.Link F G) {x} (hx : Antitone x) :
    G.img (s.stack x) = s.stack (fun i => F.img (x i)) := by
  apply eq_of_le_of_rk_ge
  · rw [G.gc, stack_le]
    intro i hi
    rw [← G.gc]
    apply le_trans _ (s.rect_stack _ i hi)
    refine le_inf ?_ ((G.img_le _).trans inf_le_right)
    rw [h.img]
    exact G.img_mono inf_le_left
  · have e := G.gap_img (s.stack x) ⊥
    rw [← h.kernel, s.stack_gap hx (antitone_const), gap_of_le bot_le] at e
    simp_rw [← F.gap_img,gap_of_le bot_le] at e
    simpa [s.stack_rank (fun _ _ k => F.img_mono (hx k))] using e.ge

theorem Link.stack_pre (h : s.Link F G) {x} (hx : Antitone x) :
    s.stack (fun i => F.pre (x i)) = G.pre (s.stack x) := by
  have hp : Antitone (fun i => F.pre (x i)) := fun _ _ k => F.pre_mono (hx k)
  apply eq_of_le_of_rk_ge
  · rw [← G.gc,h.stack_img hp]
    exact s.stack_mono fun _ _ => (F.gc ..).mpr le_rfl
  · have e := G.gap_img (s.stack fun _ => ⊤) (s.stack x)
    rw [h.stack_img antitone_const,s.stack_gap antitone_const hx] at e
    simp_rw [F.gap_img] at e
    rw [← s.stack_gap antitone_const hp,s.stack_const, map_top,gap_of_le le_top,gap_of_le le_top] at e
    linarith


variable (s)

/-- Assemble a family of flags (normally decreasing). -/
theorem stack_full (x : ℕ → Flag A) : FullCuts (fun t => s.stack (fun i => (x i).cut t)) where
  toRegular := by
    have h i : Regular (fun t => s.pair.rect ((x i).cut t) (s.shelf i)) := by
      refine (x i).regular.map (fun z => s.pair.rect z (s.shelf i)) (rk (s.shelf i)) ?_
      intro z w
      rw [gap_eq,gap_eq,← IndepPair.sup_rect,IndepPair.rk_rect,IndepPair.rk_rect]
      exact le_of_eq (by ring)
    suffices k : ∀ j, Regular (fun t => s.part (fun i => (x i).cut t) j) from k _
    intro j
    induction j with
    | zero => simpa [part] using h 0
    | succ j ih =>
      simp_rw [part_succ]
      exact (h _).sup ih
  bot := by
    have h : ∀ᶠ t in atBot, ∀ i ∈ range (s.n+1), (x i).cut t = ⊥ :=
      (eventually_all_finset _).mpr fun _ _ => Flag.bot _
    filter_upwards [h] with t ht
    exact bot_unique (s.stack_le.mpr fun i hi => by rw [ht i (by simpa),IndepPair.bot_rect])
  top := by
    filter_upwards [(x s.n).top] with t ht
    apply top_unique
    apply le_trans _ (s.rect_stack _ _ le_rfl)
    simp [ht,s.top]

def assemble (x : ℕ → Flag A) : Flag C := (s.stack_full x).flag

@[simp] theorem cut (x : ℕ → Flag A) (t) :
    (s.assemble x).cut t = s.stack (fun i => (x i).cut t) :=
  (s.stack_full x).cut t


variable {x y : ℕ → Flag A}

theorem anti (h : Antitone x) (t) : Antitone (fun i => (x i).cut t) :=
  fun _ _ k => Flag.le_iff.mp (h k) t

theorem assemble_mono (h : ∀ i, i ≤ s.n → x i ≤ y i) : s.assemble x ≤ s.assemble y := by
  apply Flag.le_iff.mpr
  intro t
  rw [cut,cut]
  exact s.stack_mono fun i hi => Flag.le_iff.mp (h i hi) t

theorem assemble_roll (x : ℕ → Flag A) (a) :
    s.assemble (fun i => roll a (x i)) = roll a (s.assemble x) :=
  Flag.eq fun _ => by simp

theorem assemble_sup (x y : ℕ → Flag A) :
    s.assemble (fun i => x i ⊔ y i) = s.assemble x ⊔ s.assemble y :=
  Flag.eq fun _ => by simp [stack_sup]

theorem assemble_inf (hx : Antitone x) (hy : Antitone y) :
    s.assemble (fun i => x i ⊓ y i) = s.assemble x ⊓ s.assemble y :=
  Flag.eq fun t => by simpa using s.stack_inf (anti hx t) (anti hy t)

theorem assemble_blend (hx : Antitone x) (hy : Antitone y) (p) :
    s.assemble (fun i => blend p (x i) (y i)) = blend p (s.assemble x) (s.assemble y) := by
  apply le_antisymm
  · refine (le_blend _).mpr fun _ => ?_
    rw [← assemble_roll, ← assemble_roll, ← assemble_sup]
    exact s.assemble_mono fun _ _ => blend_upper ..

  · refine (blend_le _).mpr fun _ => ?_
    rw [← assemble_roll, ← assemble_roll, ← assemble_inf]
    · exact s.assemble_mono fun _ _ => blend_lower ..
    · exact fun _ _ k => (roll _).monotone (hx k)
    · exact fun _ _ k => (roll _).monotone (hy k)

variable {s}

theorem Link.assemble_img (h : s.Link F G) (hx : Antitone x) (y : ℕ → Flag A) :
    (C.clip G).img (s.assemble x) (s.assemble y) =
      s.assemble (fun i => (A.clip F).img (x i) (y i)) :=
  Flag.eq fun t => by simp [stack_sup, h.stack_img (anti hx t)]

theorem Link.assemble_pre (h : s.Link F G) (hx : Antitone x) (hy : Antitone y) :
    (C.clip G).pre (s.assemble x) (s.assemble y) =
      s.assemble (fun i => (A.clip F).pre (x i) (y i)) := by
  refine Flag.eq fun t => ?_
  simp only [Ground.cut_pre, cut, ← h.stack_pre (anti hx t)]
  exact (s.stack_inf (fun _ _ k => F.pre_mono (anti hx t k)) (anti hy t)).symm

variable (s)

def weight (i) := s.mass i / B.vol

theorem weight_nonneg (i) : 0 ≤ s.weight i :=
  div_nonneg (s.mass_nonneg i) B.pos.le

theorem weight_total : ∑ i ∈ range (s.n+1), s.weight i = 1 := by
  unfold weight
  rw [← sum_div,mass_part,s.top]
  exact div_self B.pos.ne'


theorem assemble_gap (hx : Antitone x) (hy : Antitone y) :
    gap (s.assemble x) (s.assemble y) =
      ∑ i ∈ range (s.n+1), s.weight i * gap (x i) (y i) := by
  apply mul_right_cancel₀ C.pos.ne'
  rw [Flag.gap_mul]
  simp_rw [cut, s.stack_gap (anti hx _) (anti hy _)]
  rw [integral_finsetSum _ (fun _ _ => (Flag.int ..).const_mul _), sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  rw [integral_const_mul, ← Flag.gap_mul, weight, s.vol]
  rw [mul_comm A.vol, ← mul_assoc _ B.vol, mul_right_comm _ _ B.vol, div_mul_cancel₀ _ B.pos.ne']
  ring

end Stair

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
