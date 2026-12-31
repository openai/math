module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.LiftTall
public import OAI.NumberTheory.Langlands.LatticeModifications.SlotSplit

/-!
# Product estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


/-- Product error propagation: local budget M, error e. -/
structure Budget where
  M : ℝ
  unit : 1 ≤ M
  e : ℝ
  positive : 0 < e

namespace Budget

variable (p : Budget)

def gap (n : ℕ) := n * p.M^n * p.e

lemma pos : 0 < p.M := lt_of_lt_of_le one_pos p.unit

lemma step (n) : p.e * p.M^n + p.M * p.gap n ≤ p.gap (n+1) := by
  unfold gap
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  have := le_mul_of_one_le_right (mul_nonneg p.positive.le (pow_nonneg p.pos.le n)) p.unit
  linarith

lemma gap_nonneg (n) : 0 ≤ p.gap n :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.pos.le _)) p.positive.le

lemma prod_bound {S : Finset ℕ} {v : ℕ → ℝ} (h : ∀ s ∈ S, |v s| ≤ p.M) :
    |∏ s ∈ S, v s| ≤ p.M ^ S.card := by
  rw [abs_prod,← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) h

lemma prod_close {S : Finset ℕ} {x y : ℕ → ℝ}
    (hx : ∀ s ∈ S, |x s| ≤ p.M) (hy : ∀ s ∈ S, |y s| ≤ p.M)
    (h : ∀ s ∈ S, |x s - y s| ≤ p.e) :
    |(∏ s ∈ S, x s) - ∏ s ∈ S, y s| ≤ p.gap S.card := by
  induction S using Finset.induction with

  | empty => simp [gap]
  | @insert s S n ih =>
    rw [forall_mem_insert] at h hx hy
    rw [card_insert_of_notMem n,prod_insert n,prod_insert n]
    refine (abs_sub_le _ (y s * ∏ s ∈ S, x s) _).trans (le_trans ?_ (p.step _))
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
    exact add_le_add
      (mul_le_mul h.1 (p.prod_bound hx.2) (abs_nonneg _) p.positive.le)
      (mul_le_mul hy.1 (ih hx.2 hy.2 h.2) (abs_nonneg _) p.pos.le)

end Budget

variable {N : Ac.{0}} [Tensor N]

structure Studio (b : Book N Token) (c : Cost N) (W : Tokens) : Prop where
  valid : b.Valid W
  meter : c.Meter
  split : b.SlotSplit W

variable {b : Book N Token} {c : Cost N} {W : Tokens} {S : Finset ℕ} {s : ℕ}

def crop (S : Finset ℕ) (A : Tokens) := A.onSlots S

lemma crop_sub (S A) : crop S A ⊆ A := filter_subset _ _

lemma crop_id {A : Tokens} (h : A.slots ⊆ S) : crop S A = A :=
  filter_true_of_mem fun _ m => h (Tokens.slot_mem m)

lemma crop_union (S A B) : crop S (A ∪ B) = crop S A ∪ crop S B := filter_union ..

lemma crop_none (X) : crop ∅ X = ∅ := by simp [crop,Tokens.onSlots]

lemma crop_slots (S A) : (crop S A).slots ⊆ S := by
  rw [crop,Tokens.slots_onSlots]; exact inter_subset_right

lemma cross_crop (n : s ∉ S) (X Y) : Disjoint (crop {s} X).slots (crop S Y).slots :=

  (disjoint_singleton_left.mpr n).mono (crop_slots ..) (crop_slots ..)

lemma crop_add (n : s ∉ S) (X) : CatWords (crop {s} X) (crop S X) (crop (insert s S) X) := by
  refine ⟨Tokens.disjoint_of_slots (cross_crop n ..), ?_⟩
  ext
  simp only [mem_union,crop,Tokens.mem_onSlots,mem_singleton,mem_insert,and_or_left]

namespace Studio
variable (h : Studio b c W)
include h

lemma rank_prod {X} (x : X ⊆ W) (S) :
    c.rank (b.v (crop S X)) = ∏ s ∈ S, c.rank (b.v (crop {s} X)) := by
  induction S using Finset.induction with
  | empty => rw [crop_none,← h.meter.rank_iso h.valid.unit_iso.iso,h.meter.rank_unit,prod_empty]
  | @insert s S n ih =>
    have i := h.split (crop_add n X) ((crop_sub ..).trans x) (cross_crop n ..)
    rw [prod_insert n,← ih,← h.meter.rank_tensor,h.meter.rank_iso i.iso]

lemma side {X Y Z X' Y' V : Tokens} {e}
    (r : CatWords X V Y) (s : CatWords Z X X') (t : CatWords Z Y Y')
    (u : Y' ⊆ W) (d : Disjoint Z.slots Y.slots)
    (k : High c (b.mul X V Y) e) :
    High c (b.mul X' V Y') (c.rank (b.v Z) * e) := by
  have q : CatWords X' V Y' := deg_cat (by rw [←s.add,add_assoc,r.add,t.add])
  exact k.side h.meter
    (h.split s (q.left.trans u) (d.mono_right (Tokens.slots_mono r.left)))
    (h.split t u d)
    (h.valid.assoc s q r t u)

omit h in
lemma crop_cat {X V Y} (j : CatWords X V Y) (S) :
    CatWords (crop S X) (crop S V) (crop S Y) :=
  ⟨j.disj.mono (crop_sub ..) (crop_sub ..),by rw [← j.eq,crop_union]⟩

lemma high_step {X V Y e f} (j : CatWords X V Y) (u : Y ⊆ W) (n : s ∉ S)
    (k : High c (b.mul (crop {s} X) (crop {s} V) (crop {s} Y)) e)
    (l : High c (b.mul (crop S X) (crop S V) (crop S Y)) f) :
    High c (b.mul (crop (insert s S) X) (crop (insert s S) V) (crop (insert s S) Y))
      (c.rank (b.v (crop S X))*e + c.rank (b.v (crop {s} Y))*f) := by
  have g : CatWords (crop {s} Y) (crop S X) _ :=
    ⟨Tokens.disjoint_of_slots (cross_crop n ..),rfl⟩
  have r : CatWords (crop (insert s S) X) (crop {s} V) (crop {s} Y ∪ crop S X) :=
    deg_cat (by rw [←(crop_add n X).symm.add, add_assoc,(crop_cat j _).add,g.symm.add])
  have t : CatWords (crop {s} Y ∪ crop S X) (crop S V) (crop (insert s S) Y) :=
    deg_cat (by rw [← g.add,add_assoc,(crop_cat j _).add,(crop_add n Y).add])
  have w := (crop_sub (insert s S) Y).trans u
  exact High.seq h.meter h.valid r t (crop_add n V) w
    (h.side (crop_cat j _) (crop_add n X).symm g.symm (t.left.trans w) (cross_crop n ..).symm k)
    (h.side (crop_cat j _) g (crop_add n Y) w (cross_crop n ..) l)

lemma high_prod {X V Y} (p : Budget) (j : CatWords X V Y) (u : Y ⊆ W)
    (μ : ℕ → ℝ) (pos : ∀ s, 0 ≤ μ s)
    (x : ∀ s ∈ S, c.rank (b.v (crop {s} X)) ≤ p.M * μ s)
    (y : ∀ s ∈ S, c.rank (b.v (crop {s} Y)) ≤ p.M * μ s)
    (g : ∀ s ∈ S, High c (b.mul (crop {s} X) (crop {s} V) (crop {s} Y)) (p.e * μ s)) :
    High c (b.mul (crop S X) (crop S V) (crop S Y)) (p.gap S.card * ∏ s ∈ S, μ s) := by
  induction S using Finset.induction with
  | empty =>
    rw [crop_none,crop_none,crop_none]
    simp only [Budget.gap,card_empty,Nat.cast_zero,zero_mul]
    exact High.empty h.meter h.valid (empty_subset _)
  | @insert s S n ih =>
    rw [forall_mem_insert] at x y g
    refine (h.high_step j u n g.1 (ih x.2 y.2 g.2)).mono ?_
    have d := Finset.prod_le_prod₀ (fun _ _ => h.meter.rank_nonneg _) x.2
    rw [←h.rank_prod (j.left.trans u),prod_mul_distrib,prod_const] at d
    have a := mul_le_mul_of_nonneg_right d (mul_nonneg p.positive.le (pos s))

    have ps : 0 ≤ ∏ s ∈ S, μ s := prod_nonneg (fun _ _ => pos _)
    have b := mul_le_mul_of_nonneg_right y.1 (mul_nonneg (p.gap_nonneg S.card) ps)
    rw [card_insert_of_notMem n,prod_insert n]
    linarith only [a,b,mul_le_mul_of_nonneg_right (p.step S.card) (mul_nonneg (pos s) ps)]

end Studio


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
