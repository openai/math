module

public import OAI.NumberTheory.Langlands.SeparationChain
import OAI.NumberTheory.Langlands.Score.NormalizedBounds
import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Sharp distance bounds along a projection chain

Squared edge lengths are nondecreasing. Every squared chord length
is bounded on both sides by the number of slots added times the
first or last squared edge length, respectively.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation

open Score ArrayLens

private theorem quad {Λ : Type*} [CompleteLattice Λ] [Ranked Λ] [CutOK Λ]
    {A B C D : Score Λ} (ha : A.L2) (hb : B.L2) (hc : C.L2) (hd : D.L2) :
    A.nd2 C^2 + B.nd2 D^2 ≤ A.nd2 B^2 + C.nd2 B^2 + A.nd2 D^2 + C.nd2 D^2 := by
  have hp : (0 : ℝ) ≤ 1/2 := by norm_num
  have hs : 1/2 + 1/2 = (1 : ℝ) := by norm_num
  have h₁ := nd2_sq_combo_le ha hc hb hp hp hs
  have h₂ := nd2_sq_combo_le ha hc hd hp hp hs
  let M := A.scale (1/2) + C.scale (1/2)
  have hm : M.L2 := (ha.scale _).add (hc.scale _)
  have h₃ := (sq_nonneg _).trans (nd2_sq_combo_le hb hd hm hp hp hs)
  rw [nd2_comm B M, nd2_comm D M] at h₃
  linarith

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
    {L n m k : ℕ}

def chordSq (D : WordFamily L E) (hn : n ≤ k) :=
  (D k).nd2 (place (Fin.castLEEmb hn) (D n)) ^ 2

def stepSq (D : WordFamily L E) (n : ℕ) := chordSq D (Nat.le_succ n)

theorem stepSq_nonneg (D : WordFamily L E) (n : ℕ) : 0 ≤ stepSq D n := sq_nonneg _

theorem chordSq_self (D : WordFamily L E) (n : ℕ) : chordSq D (le_refl n) = 0 := by
  simp [chordSq, show Fin.castLEEmb (le_refl n) = .refl _ from rfl]

theorem stepSq_eq (D : WordFamily L E) (n) :
    stepSq D n = (D (n+1)).nd2 (place (Fin.castAddEmb 1) (D n)) ^ 2 := rfl

@[simp] theorem stepSq_shifted (D : WordFamily L E) (k n) :
    stepSq (shifted D k) n = stepSq D (k+n) := by
  rw [stepSq_eq, place_shifted_front, shifted, nd2_absorb]
  rfl

private theorem chord_quad [QLinear C] {I J : Type*} [Finite I] [Finite J]
    {p : ArrayLens I J} {A B U V : Score (Sb (copies J E))}
    (h : p.Drops A B) (g : p.Drops V U) :
    A.nd2 B^2 + B.nd2 U^2 ≤ A.nd2 U^2 ∧ A.nd2 U^2 ≤ A.nd2 B^2 + A.nd2 V^2 := by
  refine ⟨h.pyth g.l2 g.fixed, ?_⟩
  have hv := g.pyth h.l2 h.fixed
  rw [nd2_comm V B, nd2_comm V U] at hv
  linarith [quad h.source h.l2 g.l2 g.source]

namespace SlotChain

variable [QLinear C] {D : WordFamily L E} (h : SlotChain m D)

include h

theorem chord_eq (hn : n ≤ k) (hk : k ≤ m) (e : Fin n ↪ Fin k) :
    chordSq D hn = (D k).nd2 (place e (D n)) ^ 2 := by
  rw [chordSq, (h.sym hk).nd2 _ _ e]

theorem chord_step (hn : n ≤ k) (hk : k < m) :
    stepSq D k + chordSq D hn ≤ chordSq D (Nat.le_succ_of_le hn) ∧
    chordSq D (Nat.le_succ_of_le hn) ≤ stepSq D k + chordSq D (Nat.succ_le_succ hn) := by
  have d := drops_place (h.drops (hn.trans_lt hk))
    (addEmb (Fin.castLEEmb hn) (.refl (Fin 1)))
  rw [addEmb_last, ← place_trans, castAdd_addEmb, place_trans] at d
  have g := chord_quad (h.drops hk) d
  rw [nd2_place, ← place_trans] at g
  rw [h.chord_eq (Nat.le_succ_of_le hn) hk ((Fin.castLEEmb hn).trans (Fin.castAddEmb 1)),
    h.chord_eq (Nat.succ_le_succ hn) hk (addEmb (Fin.castLEEmb hn) (.refl (Fin 1)))]
  exact g

theorem step_mono (hn : n ≤ k) (hk : k < m) : stepSq D n ≤ stepSq D k := by
  induction k, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hn ih =>
    obtain ⟨h₁,h₂⟩ := h.chord_step (Nat.le_succ k) hk
    exact (ih (by omega)).trans (le_of_add_le_add_left (h₁.trans h₂))

theorem chord_low (hn : n ≤ k) (hk : k ≤ m) :
    ((k:ℝ) - n) * stepSq D n ≤ chordSq D hn := by
  induction k, hn using Nat.le_induction with
  | base => simp [chordSq_self]
  | succ k hn ih =>
    push_cast
    linarith [ih (by omega), (h.chord_step hn hk).1, h.step_mono hn hk]

theorem chord_high (hn : n ≤ k) (hk : k ≤ m) :
    chordSq D hn ≤ ((k:ℝ) - n) * stepSq D (k-1) := by
  induction hn using Nat.decreasingInduction with
  | self => simp [chordSq_self]
  | of_succ n hn ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.succ_sub_one] at ih ⊢
      push_cast at ih ⊢
      linarith [(h.chord_step (Nat.le_of_succ_le_succ hn) hk).2]

end OAI.NumberTheory.Langlands.Separation.SlotChain
