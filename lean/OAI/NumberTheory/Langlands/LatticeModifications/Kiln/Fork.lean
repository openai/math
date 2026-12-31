module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Rack.Flame

/-!
# Rack as a board: three tines per row
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

open CategoryTheory.Langlands
open Dust
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {X Y Z : N}
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

open Mirror Rack

variable {α : Type} [DecidableEq α] {J : Finset α} {E : N} {V W : Pair J → N}
variable {ι : Type} {U : ι → N}

structure Fork (J : Finset α) (U : ι → N) (X : N) (V W : Pair J → N) where
  lo : ∀ i, BTrace U X (W i)
  hi : ∀ i, BTrace U X (W i)
  side : ∀ i, BTrace U (V i) (W i)

namespace Fork

variable (F : Fork J U X V W)

def rack (m : Mixer U) : Rack J m.C X V W where
  lo i := (F.lo i).eval m
  hi i := (F.hi i).eval m
  side i := (F.side i).eval m

def Valid : Prop :=
  ∀ j, ∃ x : Bool, ∃ y z : Pair J → Bool, ∀ i,
    (F.lo i).Fits j x (z i) ∧ (F.hi i).Fits j x (z i) ∧ (F.side i).Fits j (y i) (z i)

open Classical in
def poke {κ : Type} (S : κ → N) (c : κ) (t : BTrace U (S c) Z) (k : κ) :
    BTrace U (S k) Z :=
  if h : c = k then h ▸ t else .zero

def board : Board U (src X V) W :=
  ⟨fun i k => .sub
    (.sub (poke (src X V) (.inl i.lo) (F.lo i) k) (poke (src X V) (.inl i.hi) (F.hi i) k))
    (.sub .zero (poke (src X V) (.inr i) (F.side i) k))⟩

variable {κ : Type} {S : κ → N}

private lemma fits_poke {c : κ} {t : BTrace U (S c) Z} {j} {a : κ → Bool} {z}
    (h : t.Fits j (a c) z) (k) :
    (poke S c t k).Fits j (a k) z := by
  rw [poke]
  split
  · subst k; exact h
  · rw [BTrace.Fits]; trivial

lemma Valid.board {F : Fork J U X V W} (h : F.Valid) : F.board.Valid := by
  intro j
  obtain ⟨x,y,z,w⟩ := h j
  let a : Key J → Bool := Sum.elim (fun _ => x) y
  refine ⟨a,z, fun i k => ?_⟩
  simp only [Fork.board, BTrace.Fits]
  exact ⟨⟨fits_poke (a := a) (w i).1 k, fits_poke (a := a) (w i).2.1 k⟩,
    trivial, fits_poke (a := a) (w i).2.2 k⟩

private lemma eval_poke [Finite κ] (c : κ) (t : BTrace U (S c) Z) (m : Mixer U) (k) :
    (poke S c t k).eval m =
      bipro.incl (fun i => S i ⊗ₒ m.C) k ≫ₐ bipro.proj _ c ≫ₐ t.eval m := by
  rw [poke]
  split
  · subst k; rw [bipro.incl_proj_seq]
  · rename_i h; rw [BTrace.eval, bipro.incl_proj_ne_seq _ (Ne.symm h)]

set_option backward.isDefEq.respectTransparency.types false in
lemma matrix (m : Mixer U) :
    bipro.matrix (fun i k => (F.board.entry i k).eval m) = (F.rack m).d := by
  refine bipro.ext fun i k => ?_
  rw [bipro.entry_matrix, bipro.entry, d_proj, row, Mor.seq_add, Mor.seq_sub]
  simp only [board, BTrace.eval, eval_poke, zero_sub, sub_neg_eq_add]
  rfl

lemma test (H : G.c.Cut X) (h : ℝ) (m : Mixer U) :
    F.board.test G.c (pinch V H) (fun i => G.floor h (W i)) m =
      (F.rack m).price G H h := by
  rw [Board.test, Palet.charge, matrix, price, ← G.pool_floor]
  rfl

variable [BoardKit] [Finite ι]

lemma Valid.price_le {F : Fork J U X V W} (h : F.Valid)
    (H : G.c.Cut X) (b : ℝ) {m n : Mixer U}
    {x y : ∀ j, Spigot (U j)} (hm : m.Runs G.rank x) (hn : n.Runs G.rank y)
    (beats : ∀ j, G.c.Beats (x j) (y j)) :
    (F.rack n).price G H b ≤ (F.rack m).price G H b := by
  rw [← test, ← test]
  exact BoardKit.test_le h.board hm hn beats ..

end Fork
end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
