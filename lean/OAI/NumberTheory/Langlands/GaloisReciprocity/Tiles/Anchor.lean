module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepKit

/-!
# Static reduction to deep readings with standard parameters

* `Stage.read`: positive, heat Z after row translation from Y.
  Change radix/repeat letters, ignore small outer offset alphabet.
* `Stage.hide`: negative, cool Z while keeping Y after column
  translation from Z. Any unit coefficients work at Y radix, for
  bounded directions; also unbounded when coefficients are on-grid.

`Anchor` states the reduction independently of any sign or shape
constraints on which directions admit synthesis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Real

namespace Stage

/-- Row readings, with no offset or auxiliary alphabet. -/
def bare (n N : ℕ) [NeZero n] [NeZero N] {r J : ℕ} (v : Fin r → ℝ)
    (θ : Fin J → ℝ) :
    Port (torus J N) ((torus J N).prod (torus r n)) where
  get x j := x.1 j + row N v (atPoint x.2) (θ j) 0
  put x z := (fun j => z j - row N v (atPoint x.2) (θ j) 0, x.2)
  get_put := by simp
  put_get := by simp
  put_put _ _ _ := rfl

abbrev letter (n : ℕ) [NeZero n] : Alphabet := .ofFinite (ZMod n)

/-- Unit interval representative. -/
def fraction (n : ℕ) [NeZero n] (z : letter n) : ℝ :=
  (ZMod.val z : ℝ) / n

lemma letter_card (n : ℕ) [NeZero n] : Nat.card (letter n) = n := Nat.card_zmod n

lemma fraction_abs (n : ℕ) [NeZero n] (z : letter n) : |fraction n z| ≤ 1 := by
  have : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [fraction, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact_mod_cast (ZMod.val_lt z).le

/-- As DeepRange, but no power-of-five constraint. -/
structure FullRange (C : ℕ) (T : ℝ) (n N J : ℕ) : Prop where
  ylarge : C * T ≤ log n
  ymax : log n ≤ exp T
  large : C * T ≤ log N
  nonempty : 0 < J
  max : J * log N ≤ exp T

structure Reduction (K r C : ℕ) (H : ℕ := 0) : Prop where
  larger : K < C
  positive {T : ℝ} (time : 1 ≤ T) (n N J : ℕ) [NeZero n] [NeZero N]
      (range : FullRange C T n N J) :
    ∃ (D : ℕ) (_ : NeZero D), DeepRange K T n D J ∧
      log N ≤ 2 * log D ∧
      (∀ x : ℝ, N * |x| ≤ n * exp T → D * |x| ≤ n * exp (-(K:ℝ) * T)) ∧
      ∀ (O B : Alphabet), log (Nat.card O) ≤ K*T →
      ∃ (A : Alphabet) (q : Port
        (((torus J D).prod (O.prod (torus r n))).prod B)
        (((torus J N).prod (torus r n)).prod A)),
      ∀ {S : Static} {F : Climate S}, F.Valid →
      ∀ (v v' : Fin r → ℝ), (∀ i, |v i - v' i| ≤ 1/(n:ℝ)) →
      ∀ (θ : Fin J → ℝ), (∀ j, N * |θ j| ≤ n * exp T) →
      ∀ (offset : O → Fin J → ℝ),
        dist (F.tag ((bare n N v θ).trans (.left _ A)) (1/√(J * log N)))
             (F.tag ((read n D v' θ O offset).trans ((Port.left _ B).trans q)) (1/√(J * log D)))
        ≤ C * √(T / log N)
  negative_any {T : ℝ} (time : 1 ≤ T) (n : ℕ) [NeZero n]
      (lo : C*T ≤ log n) (hi : log n ≤ exp T)
      (V : Alphabet) (size : log (Nat.card V) ≤ log n) (u : V → ℝ) (bound : ∀ z, |u z| ≤ 1) :
    ∃ (D : ℕ) (w : V → ℝ), DeepRange K T n D 1 ∧
      log n ≤ 2 * log D ∧ Negative K T D 1 V w ∧
      ∀ {S : Static} {F : Climate S}, F.Valid →
      ∀ (v v' : Fin r → ℝ), (∀ i, |v i - v' i| ≤ 1/(n:ℝ)) →
        ((∀ z, ∃ k : ℤ, n * u z = k) ∨ (∀ i, |v' i| ≤ exp (H*T))) →
        dist (F.tag (hide V n v u) (-1/√(log n)))
             (F.tag (hide V n v' w) (-1/√(log D)))
        ≤ C * √(T / log n)

lemma Reduction.negative {K r C H : ℕ} (self : Reduction K r C H)
    {T : ℝ} (time : 1 ≤ T) (n : ℕ) [NeZero n]
      (lo : C*T ≤ log n) (hi : log n ≤ exp T) :
    ∃ (D : ℕ) (u : letter n → ℝ), DeepRange K T n D 1 ∧
      log n ≤ 2 * log D ∧ Negative K T D 1 (letter n) u ∧
      ∀ {S : Static} {F : Climate S}, F.Valid →
      ∀ (v v' : Fin r → ℝ), (∀ i, |v i - v' i| ≤ 1/(n:ℝ)) →
        dist (F.tag (hide (letter n) n v (fraction n)) (-1/√(log n)))
             (F.tag (hide (letter n) n v' u) (-1/√(log D)))
        ≤ C * √(T / log n) := by
  obtain ⟨D,w,d,c,l,h⟩ := self.negative_any time n lo hi (letter n)
    (by rw [letter_card]) (fraction n) (fraction_abs n)
  refine ⟨D,w,d,c,l,?_⟩
  intro S F hf v v' hv
  refine h hf v v' hv (.inl ?_)
  intro z
  refine ⟨ZMod.val z,?_⟩
  have : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [fraction, Int.cast_natCast]
  field_simp

end Stage

class Anchor : Prop where
  reduce_any (K r H : ℕ) : ∃ C, Stage.Reduction K r C H

lemma Anchor.reduce [Anchor] (K r : ℕ) : ∃ C, Stage.Reduction K r C :=
  Anchor.reduce_any ..

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
