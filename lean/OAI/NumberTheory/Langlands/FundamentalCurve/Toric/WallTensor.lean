module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Deck.DeckMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Tensoring walls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {v : R.Place} {A B : R.Bundle}

namespace Wall

@[implicit_reducible] def plain (v : R.Place) (A : R.Bundle) : Wall v A where
  Block := Unit
  dst _ := A
  row _ := aid _
  back _ := aid _
  self _ := Mor.aid_seq _
  other h := (h (Subsingleton.elim _ _)).elim

variable (w : Wall v A) (z : Wall v B)

open Deck in
@[implicit_reducible] def tensor : Wall v (A.tensor B) where
  Block := w.Block × z.Block
  dst r := (w.dst r.1).tensor (z.dst r.2)
  row r := right v (w.row r.1) (aid _) ≫ₐ left v (aid _) (z.row r.2)
  back r := left v (aid _) (z.back r.2) ≫ₐ right v (w.back r.1) (aid _)
  self r := by
    rw [Mor.seq_assoc, ← Mor.seq_assoc (right ..), ← right_seq, w.self, Mor.aid_seq,
      right_aid, Mor.aid_seq, ← left_seq, z.self, Mor.aid_seq]
    exact left_aid v
  other := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    dsimp only
    rw [Mor.seq_assoc, ← Mor.seq_assoc (right ..), ← right_seq, Mor.aid_seq]
    by_cases hac : a = c
    · subst c
      have hbd : b ≠ d := fun k => h (by rw [k])
      rw [w.self, right_aid, Mor.aid_seq, ← left_seq, z.other hbd, left_zero]
    · rw [w.other hac, right_zero, Mor.zero_seq, Mor.seq_zero]

lemma mass_plain (v : R.Place) (A : R.Bundle) : (plain v A).mass = A.rank := by
  simp [plain, mass]

lemma mass_tensor : (w.tensor z).mass = w.mass * z.mass := by
  simp only [mass, tensor]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => R.rank_tensor ..

open Deck in
private lemma kill {D E : R.Bundle} (f : Mor D.obj A.obj) (g : Mor E.obj B.obj)
    {a : w.Block} {b : z.Block}
    (h : (deck v).map f ≫ₐ w.row a = 0 ∨ (deck v).map g ≫ₐ z.row b = 0) :
    (deck v).map (f ⊗ₐ g) ≫ₐ (w.tensor z).row (a,b) = 0 := by
  dsimp only [tensor]
  rw [← right_map, ← Mor.seq_assoc, ← right_seq, Mor.seq_aid]
  rcases h with h|h
  · rw [h, right_zero, Mor.zero_seq]
  let W := (w.dst a).obj
  have k (r : Mor (deck v D.obj) (deck v W)) :
      right v r g = right v r (aid _) ≫ₐ left v (aid _) ((deck v).map g) := by
    rw [left_map, ← right_map, ← right_seq, Mor.aid_seq, AF.map_aid, Mor.seq_aid]
  rw [k, Mor.seq_assoc, ← left_seq, h, left_zero, Mor.seq_zero]

end Wall

namespace Loads
variable [Compatible R] {ι : Type} {p : ι → R.Place}
  {w : ∀ i, Wall (p i) A} {z : ∀ i, Wall (p i) B}
  {h : ∀ i, (w i).Block → Prop} {k : ∀ i, (z i).Block → Prop}
  {x : A.Cut} {y : B.Cut} {c d : ℝ}

lemma mono (l : Loads w h x c) (hu : c ≤ d) : Loads w h x d := by
  obtain ⟨D,f,a,hd,ha,rfl,hf⟩ := l
  exact ⟨D,f,a,hd,by linarith,rfl,hf⟩

lemma tensor (l : Loads w h x c) (m : Loads z k y d) :
    Loads (fun i => (w i).tensor (z i)) (fun i r => h i r.1 ∧ k i r.2)
      (x.tensor y) (c+d) := by
  obtain ⟨D,f,a,hd,ha,rfl,hf⟩ := l
  obtain ⟨E,g,b,he,hb,rfl,hg⟩ := m
  refine ⟨D.tensor E, f ⊗ₐ g, a+b, ?_, by linarith, ?_, ?_⟩
  · rw [Bundle.hn_tensor, hd, he]
    exact IndepPair.tensor_constant ..
  · rw [Bundle.map_tensor, Mor.range_tensor]
  · rintro i ⟨r,s⟩ n
    apply Wall.kill
    by_cases h₁ : h i r
    · right; exact hg i s (fun h₂ => n ⟨h₁,h₂⟩)
    · left; exact hf i r h₁

lemma plain (p : ι → R.Place) (n : A.Neutral) :
    Loads (fun i => Wall.plain (p i) A) (fun _ _ => True) ⊤ 0 := by
  refine ⟨A,aid _,0,Bundle.hn_eq_zero.mpr n, by norm_num, ?_, fun _ _ h => (h trivial).elim⟩
  rw [Bundle.map_aid, Mor.range_aid]

end Loads
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
