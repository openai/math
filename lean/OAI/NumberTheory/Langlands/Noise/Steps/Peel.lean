module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Card

/-!
# Peeling a random-access chart partition

Finite metric-like space, with unit balls of substantial mass. We want
few centers, bounded distance to assigned center, and the assignment to be
constant on the unit ball for almost every input. Pick any remaining
center. On the remainder, some annulus has tiny size relative to interior
by telescoping. Peel off the ball. Centers so chosen are separated,
bounding their number.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Noise

structure Steps (X : Type) where
  near : ℕ → X → X → Prop
  refl (i x) : near i x x
  symm {i x y} : near i x y → near i y x
  tri {i j x y z} : near i x y → near j y z → near (i + j) x z

namespace Steps

variable {X : Type} (p : Steps X)

lemma mono {i j x y} (h : p.near i x y) (hij : i ≤ j) : p.near j x y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact p.tri h (p.refl d _)

variable [Finite X] {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : (Nat.card X : ℝ) < (1 + ε) ^ m)
include hε hm

private lemma annulus {S : Set X} {z : X} (hz : z ∈ S) :
    let B i := {x ∈ S | p.near i z x}
    ∃ i, 1 ≤ i ∧ i + 1 ≤ 2 * m ∧
      ((B (i + 2) \ B i).ncard : ℝ) ≤ ε * (B (i + 1)).ncard := by
  intro B
  by_contra! h
  have mono {i j} (hij : i ≤ j) : B i ⊆ B j :=
    fun _ hx ↦ ⟨hx.1, p.mono hx.2 hij⟩
  have g (n : ℕ) (hn : n ≤ m) : (1 + ε) ^ n ≤ (B (2*n+1)).ncard := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr
        (show (B 1).Nonempty from ⟨z, hz, p.refl ..⟩)
    | succ n ih =>
      let i := 2*n+1
      have hh := h i (by omega) (by omega)
      have ge : (1 + ε) ^ n ≤ ((B (i + 1)).ncard : ℝ) :=
        (ih (by omega)).trans (by exact_mod_cast Set.ncard_le_ncard (mono (Nat.le_succ i)))
      rw [pow_succ', show 2 * n.succ + 1 = i + 2 by omega,
        ← Set.ncard_sdiff_add_ncard_of_subset (mono (Nat.le_add_right i 2)),
        Nat.cast_add, add_mul, one_mul, add_comm]
      exact add_le_add ((mul_le_mul_of_nonneg_left ge hε.le).trans hh.le) (ih (by omega))
  exact hm.not_ge ((g m le_rfl).trans (by exact_mod_cast Set.ncard_le_card _))

private lemma peel (S : Set X) :
    ∃ f : X → X, ∃ bad : Set X,
      (∀ x ∈ S, f x ∈ S ∧ p.near (2*m) (f x) x) ∧
      (∀ x ∈ S, ∀ y ∈ S, p.near 2 (f x) (f y) → f x = f y) ∧
      (bad.ncard : ℝ) ≤ ε * S.ncard ∧
      ∀ x ∈ S, x ∉ bad → ∀ y ∈ S, p.near 1 x y → f x = f y := by
  classical
  induction S using (measure (Set.ncard (α := X))).wf.induction with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · exact ⟨id, ∅, by simp⟩
    let B i := {x ∈ S | p.near i z x}
    obtain ⟨i, hi, hi', hv⟩ := p.annulus hε hm hz
    let A := B (i+2) \ B i
    let T := S \ B (i+1)
    obtain ⟨f, bad, hf, sep, hb, stable⟩ := ih T (Set.ncard_lt_ncard
      ⟨Set.sdiff_subset, fun h ↦ (h hz).2 ⟨hz, p.refl ..⟩⟩)
    refine ⟨fun x ↦ if x ∈ B (i+1) then z else f x, bad ∪ A, ?_, ?_, ?_, ?_⟩
    · intro x hx
      dsimp only
      split
      · rename_i h; exact ⟨hz, p.mono h.2 hi'⟩
      · rename_i h
        obtain ⟨⟨hf', -⟩, hn⟩ := hf x ⟨hx, h⟩
        exact ⟨hf', hn⟩
    · have hn (x) (hx : x ∈ T) : ¬p.near 2 z (f x) := by
        obtain ⟨hs, hb⟩ := (hf x hx).1
        exact fun h ↦ hb ⟨hs, p.mono h (by omega)⟩
      intro x hx y hy
      dsimp only
      split_ifs with h h' h'
      · exact fun _ ↦ rfl
      · exact fun hxy ↦ (hn y ⟨hy, h'⟩ hxy).elim
      · exact fun hxy ↦ (hn x ⟨hx, h⟩ (p.symm hxy)).elim
      · exact sep x ⟨hx, h⟩ y ⟨hy, h'⟩
    · rw [← Set.ncard_sdiff_add_ncard_of_subset
        (show B (i+1) ⊆ S from fun _ h ↦ h.1), Nat.cast_add, mul_add]
      exact (by exact_mod_cast Set.ncard_union_le bad A :
        ((bad ∪ A).ncard : ℝ) ≤ bad.ncard + (A.ncard : ℝ)).trans (add_le_add hb hv)
    · intro x hx hgood y hy hxy
      have core (h : p.near (i+2) z x) : p.near i z x := by
        by_contra hn
        exact hgood (.inr ⟨⟨hx, h⟩, fun g ↦ hn g.2⟩)
      dsimp only
      split_ifs with h h' h'
      · rfl
      · exact False.elim (h' ⟨hy, p.tri (core (p.mono h.2 (by omega))) hxy⟩)
      · exact False.elim (h ⟨hx, p.mono (core (p.tri (j := 1) h'.2 (p.symm hxy))) (by omega)⟩)
      · exact stable x ⟨hx, h⟩ (fun h ↦ hgood (.inl h)) y ⟨hy, h'⟩ hxy

/-- If the unit balls contain copies of Y, obtain a partition with at
most |X|/|Y| centers and bad fraction ≤ ε. -/
lemma partition {Y : Type} [Finite Y] (g : X → Y → X) (hi : ∀ x, Function.Injective (g x))
    (hg : ∀ x y, p.near 1 x (g x y)) :
    ∃ f : X → X, ∃ bad : Set X,
      (∀ x, p.near (2*m) (f x) x) ∧
      (Set.range f).ncard * Nat.card Y ≤ Nat.card X ∧
      (bad.ncard : ℝ) ≤ ε * Nat.card X ∧
      ∀ x, x ∉ bad → ∀ y, p.near 1 x y → f x = f y := by
  obtain ⟨f, b, h⟩ := p.peel hε hm Set.univ
  simp only [Set.mem_univ, true_and, forall_true_left, Set.ncard_univ] at h
  obtain ⟨hf, hs, hb, st⟩ := h
  refine ⟨f, b, hf, ?_, hb, st⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun z ↦ g z.1 z.2)
  rintro ⟨⟨_, x, rfl⟩, a⟩ ⟨⟨_, y, rfl⟩, b⟩ (h : g (f x) a = g (f y) b)
  have e : f x = f y := hs x y (p.tri (hg _ a) (by rw [h]; exact p.symm (hg ..)))
  exact Prod.ext (Subtype.ext e) (hi (f y) (by rw [e] at h; exact h))

end Steps
end OAI.NumberTheory.Langlands.Noise
