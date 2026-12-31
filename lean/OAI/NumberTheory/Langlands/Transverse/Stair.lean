module

public import OAI.NumberTheory.Langlands.Transverse.Balance
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Triangular improvement: two corners of a recursive staircase
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

variable {X Y B W V : C}

/-- `g` has `n` triangular copies of `f` (amplified by `B`). -/
def Steps (g : Mor (X ⊗ₒ W) (Y ⊗ₒ W)) (f : Mor (X ⊗ₒ V) (Y ⊗ₒ V)) (n : ℕ) (B : C) : Prop :=
  ∃ (s : Fin n → Mor (V ⊗ₒ B) W) (q : Fin n → Mor (Y ⊗ₒ W) ((Y ⊗ₒ V) ⊗ₒ B)),
    (∀ i, (tAssoc X V B).hom ≫ₐ X ◁ₐ s i ≫ₐ g ≫ₐ q i = f ▷ₐ B) ∧
    ∀ i j, i < j → (tAssoc X V B).hom ≫ₐ X ◁ₐ s i ≫ₐ g ≫ₐ q j = 0

variable {T : TensorPP P.toRawPP} {L : P.Length}

omit [Tensor C] in
lemma triangular_length (h : L.Mono) {n : ℕ} (D : P.pred X)
    (S : Fin n → P.pred X) (q : Fin n → Mor X Y) (c : ℝ)
    (hin : ∀ i, S i ≤ D) (diag : ∀ i, c ≤ L (P.map (q i) (S i)))
    (off : ∀ i j, i < j → P.map (q j) (S i) = ⊥) :
    n * c ≤ L D := by
  induction n generalizing D with
  | zero => simpa only [Nat.cast_zero, zero_mul, L.bot] using h (bot_le (a := D))
  | succ n ih =>
    rw [L.add (q (Fin.last n)) D, Nat.cast_succ, add_mul, one_mul]
    refine add_le_add ?_ ((diag _).trans (h (P.map_mono _ (hin _))))
    refine ih _ (S ∘ Fin.castSucc) (q ∘ Fin.castSucc) ?_ (fun _ => diag _) (fun _ _ h => off _ _ h)
    exact fun i => le_inf (hin _) ((P.gc _ _ _).mp (off _ _ (Fin.castSucc_lt_last i)).le)

lemma Steps.bound {g : Mor (X ⊗ₒ W) (Y ⊗ₒ W)} {f : Mor (X ⊗ₒ V) (Y ⊗ₒ V)} {n : ℕ}
    (hs : Steps g f n B) (h : Eval r T L) (D : P.pred X) :
    n * (L (P.map f (T.cyl V D)) * r B) ≤ L (P.map g (T.cyl W D)) := by
  obtain ⟨s,q,diag,off⟩ := hs
  refine triangular_length h.mono _ (fun i => P.map g
    (P.map (X ◁ₐ s i) (P.map (tAssoc X V B).hom (T.cyl B (T.cyl V D))))) q _ ?_ ?_ ?_
  · intro i
    rw [T.cyl_assoc]
    exact P.map_mono _ (T.cyl_nat _ _)
  · intro i
    rw [← P.map_seq, ← P.map_seq, ← P.map_seq, diag, ← T.cyl_map, h.cyl]
  · intro i j hij
    rw [← P.map_seq, ← P.map_seq, ← P.map_seq, off i j hij, P.map_zero]

end OAI.NumberTheory.Langlands.Transverse
