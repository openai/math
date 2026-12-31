module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Fractions
import Mathlib.Tactic.Linarith

/-!
# The price book

Reformulate shelf hypotheses in cash. Finite meets computed in
the stock lattice. Stability under adding a spectator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

open Cube Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {H : I → Studio}
variable {Y : Yard} {X : Wire H} (c : Cash U)

variable (Y) in
structure OpenBook (z : Y.Shape) (S : Shelf H Y X) : Prop where
  anti {a b} : Y.tick z a → Y.tick z b → a ≤ b → c.gap (S b) (S a) = 0
  cover {n : ℕ} {a : Fin n → Y.Fee} {b} : 0 < n →
    (∀ j, Y.tick z (a j)) → Y.tick z b → (∀ x, ∃ j, b x ≤ a j x) →
    c.gap (meet (fun j => S (a j))) (S b) = 0
  strip {a w} : 0 < w → Y.Paid z a w →
    c.gap (S a) (S (addC a w)) = U.std (w * Y.gross z)
  tail {a W F r} : 0 < W → Y.Room z a W → Y.tail z a W F r →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop, ∀ k < m,
      let h := W / (m : ℝ)
      let b := addC a (k * h)
      Y.tick z (b + h • F) ∧ c.gap (S b) (S (b + h • F)) ≤ U.std (h*(r+ε))

lemma Cash.exch_drop (A B : Stock H X) :
    c.exch (fun i => @drop (H i) _ (A i) (B i)) = c.gap A B :=
  c.exch_sub ..

lemma Cash.exch_loss (Y : Yard) (S : Shelf H Y X) (a b) :
    c.exch (loss H Y S a b) = c.gap (S a) (S b) :=
  c.exch_drop ..

lemma meet_apply {α : Type*} [Fintype α] (A : α → Stock H X) (i : I) :
    meet A i = Finset.univ.inf (fun j => A j i) := Finset.inf_apply ..

lemma Cash.exch_meet {α : Type*} [Fintype α] (A : α → Stock H X) (B : Stock H X) :
    c.exch (fun i => @drop (H i) _ (Finset.univ.inf fun j => A j i) (B i)) =
      c.gap (meet A) B := by
  simpa only [meet_apply] using c.exch_drop (meet A) B

lemma book_iff (z : Y.Shape) (S : Shelf H Y X) :
    Shelved H Y c z S ↔ OpenBook Y c z S := by

  constructor
  · rintro ⟨a,b,d,e⟩
    simp only [c.pays_iff,c.exch_loss,c.max_iff,U.std_zero] at a b d e
    refine ⟨a _ _,?_,d _ _,e _ _ _ _⟩
    intro n t f h
    rw [← c.exch_meet]
    exact b h t f
  · rintro ⟨a,b,d,e⟩
    constructor <;> simp only [c.pays_iff,c.exch_loss,c.max_iff,U.std_zero]
    · exact @a
    · intro n h t f
      rw [c.exch_meet (fun j => S (t j)) (S f)]
      exact b h
    · exact @d
    · exact @e

variable {c} {z : Y.Shape} {S : Shelf H Y X} {a b d : Y.Fee}

lemma OpenBook.mask (q : OpenBook Y c z S)
    (ha : Y.tick z a) (hb : Y.tick z b) (hd : Y.tick z d)
    (h : ∀ x, d x ≤ a x ∨ d x ≤ b x) :
    c.gap (S a) (S d) ≤ c.gap (S a) (S b) := by
  let R := fun j : Fin 2 => if j = 0 then a else b
  apply (c.rows (q.cover (a := R) (by decide)
    (fun j => by unfold R; split <;> assumption) hd ?_) _).trans
  · simp [R,Fin.sum_univ_two]
  · exact fun x => (h x).elim (fun ha => ⟨0,ha⟩) (fun hb => ⟨1,hb⟩)

namespace Yard

lemma seed {W : ℝ} (h : Y.Room z a W) (hW : 0 < W) : Y.Paid z a W := by
  simpa only [show addC a 0 = a by funext x; exact add_zero _] using h 0 W le_rfl hW (zero_add W).le

lemma slide {W r : ℝ} (h : Y.Room z a W) (hW : 0 < W)
    (hr : 0 ≤ r) (hr' : r ≤ W) : Y.tick z (addC a r) := by
  rcases hr'.eq_or_lt with rfl|lt
  · exact (seed h hW).tick'
  exact (h r (W-r) hr (by linarith) (by linarith)).tick

end Yard

/-- Perturbing the input prices and measuring the cost at the top. -/
lemma OpenBook.tip (q : OpenBook Y c z S) {W ε : ℝ}
    (hb : Y.Room z b W) (he : 0 < ε) (he' : ε ≤ W)
    (ha : Y.tick z (addC a W)) (ba : b ≤ addC a ε) :
    c.gap (S (addC a W)) (S (addC b W)) ≤ U.std (ε * Y.gross z) := by
  have t := hb (W-ε) ε (by linarith) he (by linarith)
  have u : addC b (W-ε) ≤ addC a W :=
    fun x => by have := ba x; simp only [addC] at *; linarith
  have v := q.strip he t
  rw [show addC (addC b (W-ε)) ε = addC b W by funext x; unfold addC; ring] at v
  apply (c.gap_triangle _ (S (addC b (W-ε))) _).trans
  rw [v,q.anti t.tick ha u,zero_add]

variable (E : Wire H)

abbrev sidecar (X : Wire H) : Wire H := fun i => X i ⊗ₒ E i

def guest (A : Stock H X) : Stock H (sidecar E X) :=
  fun i => (H i).g.wr (A i) (E i)

def WireRank (U : UFrame I) (X : Wire H) :=
  ∀ᶠ i in U.f, (H i).g.rank (X i) = 1


lemma guest_meet {α : Type*} [Fintype α] (A : α → Stock H X) :
    guest E (meet A) = meet (fun j => guest E (A j)) := by
  classical
  funext i
  rw [meet_apply,guest,meet_apply]
  generalize (Finset.univ (α := α)) = t
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty,Finset.inf_empty]
    apply Palet.wr_top
  | insert j t h ih => rw [Finset.inf_insert,Finset.inf_insert,Palet.wr_inf,ih]; rfl

variable {E}
variable (c) in
lemma Cash.gap_guest (he : WireRank U E) (A B : Stock H X) :
    c.gap (guest E A) (guest E B) = c.gap A B := by
  rw [← exch_drop,← exch_drop]
  apply c.exch_eq
  filter_upwards [he] with i hi
  rw [drop,guest,guest,← Palet.wr_sup,Palet.size_wr,Palet.size_wr,hi,mul_one,mul_one]
  rfl

lemma book_guest (he : WireRank U E) :
    OpenBook Y c z (fun a => guest E (S a)) ↔ OpenBook Y c z S := by
  constructor
  · rintro ⟨a,b,d,e⟩
    simp only [c.gap_guest he, ← guest_meet] at a b d e
    exact ⟨a,b,d,e⟩
  · rintro ⟨a,b,d,e⟩
    constructor <;> simp only [c.gap_guest he, ← guest_meet] <;> assumption

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
