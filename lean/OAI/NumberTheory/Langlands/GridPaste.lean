module

public import OAI.NumberTheory.Langlands.BiproData.On.BiproActor
public import OAI.NumberTheory.Langlands.PageMatrix.Box

/-! # Pasting grid matrices -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace PageMatrix

variable {A B I R : Type*} [Semiring R] [Fintype A] [Fintype B] [DecidableEq I]
variable (i : A ↪ I) (j : B ↪ I) (x : Matrix A B R)

lemma paste_entry (a b) :
    paste i j x (i a) (j b) = x a b := by
  classical
  simp [paste, Matrix.mul_apply, inc, prj, Matrix.one_apply]

lemma paste_miss_row {k} (h : k ∉ Set.range i) (l) :
    paste i j x k l = 0 := by
  have hn : ∀ a, k ≠ i a := fun a he => h ⟨_, he.symm⟩
  simp [paste, Matrix.mul_apply, inc, hn]

lemma paste_miss_col (k) {l} (h : l ∉ Set.range j) :
    paste i j x k l = 0 := by
  have hn : ∀ b, j b ≠ l := fun b he => h ⟨_, he⟩
  simp [paste, Matrix.mul_apply, prj, hn]

lemma paste_eq_sum :
    paste i j x = ∑ b, ∑ a, Matrix.single (i a) (j b) (x a b) := by
  classical
  calc
    _ = paste i j (∑ a, ∑ b, Matrix.single a b (x a b)) :=
      congrArg _ (Matrix.matrix_eq_sum_single x)
    _ = _ := by simp_rw [paste_sum, paste_single]; rw [Finset.sum_comm]

lemma paste_entrywise {N : Type*} {S : N → Type*} [∀ n, Semiring (S n)]
    (u : ∀ n, Matrix A B (S n)) {F : ((n : N) → S n) → R}
    (h : ∀ a b, F (fun n => u n a b) = x a b) (h0 : F (fun _ => 0) = 0)
    (k l) : F (fun n => paste i j (u n) k l) = paste i j x k l := by
  by_cases hk : k ∈ Set.range i
  · by_cases hl : l ∈ Set.range j
    · obtain ⟨a, rfl⟩ := hk
      obtain ⟨b, rfl⟩ := hl
      simp_rw [paste_entry, h]
    · simp_rw [paste_miss_col _ _ _ _ hl, h0]
  · simp_rw [paste_miss_row _ _ _ hk, h0]

end PageMatrix

namespace BiproData.On

open PageMatrix

variable {C : Ac} {X Y Z : C}
variable {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
variable (p : On (fun _ : I => X) Y) (q : On (fun _ : A => X) Z)

lemma actor_paste (i : A ↪ I) (j : B ↪ I) (x : Matrix A B (Mor X X)) :
    p.actor (paste i j x) = ∑ b, ∑ a, p.proj (j b) ≫ₐ x a b ≫ₐ p.incl (i a) := by
  rw [paste_eq_sum]
  simp_rw [map_sum, actor_single]

lemma actor_paste_route (i j : A ↪ I) (x : Matrix A A (Mor X X))
    (s : Mor Y Z) (hs : ∀ b, s ≫ₐ q.proj b = p.proj (j b))
    (r : Mor Z Y) (hr : ∀ a, q.incl a ≫ₐ r = p.incl (i a)) :
    p.actor (paste i j x) = s ≫ₐ q.actor x ≫ₐ r := by
  rw [actor_paste, q.actor_sum]
  simp only [Mor.sum_seq, Mor.seq_sum, ← hs, Mor.seq_assoc, hr]

lemma actor_paste_one [DecidableEq A] (i j : A ↪ I) :
    p.actor (paste i j 1) = ∑ a, p.proj (j a) ≫ₐ p.incl (i a) := by
  rw [actor_paste]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a, Matrix.one_apply_eq, show (1 : Mor X X) = aid _ from rfl,
      Mor.aid_seq]
  · intro b _ h
    simp [h]
  · simp

end BiproData.On

end OAI.NumberTheory.Langlands
