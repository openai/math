module

public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Auxiliary

/-! The macro panel splits into micro tiles. -/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Partition

open EN
open scoped Ac
set_option autoImplicit false

open WeightMonodromy.MT WeightMonodromy.WChip Analysis.Langlands.Square Filter

variable (p : ℕ) (m : ℕ) (t : ℝ) (η : ℝ)

/-- The i-th microband. -/
def tile (i : ℕ) : Image :=
  shiftTo p (2*m) (flat p (t + i * Real.log p) η)

def base := t + (2*m) * Real.log p
def edge (i : ℕ) := base p m t + i * Real.log p
def front (i : ℕ) : Image := fun x ↦
  if base p m t ≤ x.2 ∧ x.2 < edge p m t i then η else 0

private lemma tile_eq (h : 0 ≤ η) (i : ℕ) (x : Xi) :
    tile p m t η i x =
    if edge p m t i ≤ x.2 ∧ x.2 < edge p m t (i+1) then η else 0 := by
  simp only [tile, shiftTo, slide, flat, shell, Set.indicator, Set.mem_preimage,
    Set.mem_Ico, edge, base, max_eq_right h]
  push_cast
  refine if_congr (and_congr ?_ ?_) rfl rfl <;> constructor <;> intro <;> linarith

private lemma tile_top (i : ℕ) : TopLE (tile p m t η i) (max 0 η) := by
  apply Eventually.of_forall
  intro x
  simp only [tile, shiftTo, slide, flat, Set.indicator]
  split
  · exact le_rfl
  · exact le_max_left ..

lemma front_top (i : ℕ) : TopLE (front p m t η i) (max 0 η) :=
  Eventually.of_forall fun _ ↦ by unfold front; split <;> simp

variable {p} [Fact p.Prime]

lemma logP (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)

private lemma up : Monotone (edge p m t) :=
  fun _ _ hi ↦ add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (logP p).le)

private lemma from_base (i : ℕ) : base p m t ≤ edge p m t i :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (logP p).le)

private lemma front_succ (h : 0 ≤ η) (i : ℕ) :
    front p m t η (i+1) = front p m t η i ⊔ tile p m t η i := by
  funext x
  rw [Pi.sup_apply, tile_eq _ _ _ _ h]
  have a := from_base (p := p) m t i
  have b := up (p := p) m t i.le_succ
  unfold front
  split_ifs <;> grind

private lemma tile_band {d : ℕ} (h : 0 ≤ η) {i : ℕ} (hi : i+1 ≤ d) :
    InBand (tile p m t η i) (Set.Icc (base p m t) (edge p m t d)) := by
  refine Eventually.of_forall fun x ↦ ?_
  rw [tile_eq _ _ _ _ h]
  split
  · rename_i h
    exact fun _ ↦ ⟨(from_base ..).trans h.1, h.2.le.trans (up m t hi)⟩
  · exact fun e ↦ (e rfl).elim

variable [Env] {B : Bank} [B.Radial]
  (O : Optic B p .base) [O.Radial]
  {C : Sample p 1}

/-- Macro panel fits and splits as the join over the first block of tiles. -/
theorem panel_split (d : ℕ) (h : 0 ≤ η)
    (width : d * Real.log p ≤ C.width)
    (fit : ∀ i, WFit .base C m (tile p m t η i)) :
    WFit .base C m (front p m t η d) ∧
    aux O C m η (front p m t η d) =
      (Finset.range d).sup fun i ↦ aux O C m η (tile p m t η i) := by
  let I := Set.Icc (base p m t) (edge p m t d)
  have hn : Narrow C.width I := narrow_Icc (by unfold edge; linarith)
  suffices ∀ n, n ≤ d →
      InBand (front p m t η n) I ∧ WFit .base C m (front p m t η n) ∧
      aux O C m η (front p m t η n) =
        (Finset.range n).sup fun i ↦ aux O C m η (tile p m t η i) from
    (this _ le_rfl).2
  intro n
  induction n with
  | zero =>
    intro _
    have e : front p m t η 0 = 0 := by
      funext x
      simp [front, edge]
    rw [e]
    exact ⟨inBand_zero I, fits_zero (by unfold stackBudget; have := logP p; positivity),
      by rw [aux_zero, Finset.range_zero, Finset.sup_empty]⟩
  | succ i ih =>
    intro hi
    obtain ⟨b, f, e⟩ := ih (Nat.le_of_succ_le hi)
    have b' := tile_band (p := p) m t η h hi
    have f' := f.sup (fit i) hn b b'
    rw [front_succ _ _ _ h]
    refine ⟨b.sup b', f', ?_⟩
    rw [aux_sup O f (fit i) f' (front_top ..) (tile_top ..), e,
      Finset.range_add_one, Finset.sup_insert, sup_comm]

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Partition
