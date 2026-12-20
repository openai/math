/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Defs

namespace OAI.NumberTheory.RankCircuits.Pas

open scoped BigOperators

variable {A I : Type*} {ε : ℝ}

/-- Use `g` where mask `p` is true; `f` elsewhere. -/
@[expose] public def splice (p : A → Bool) (f g : A → I) : A → I :=
  fun a => if p a then g a else f a

private lemma mean_close {B : Type*} [Fintype B] [Nonempty B] (f g : B → ℝ)
    (h : ∀ b, |f b - g b| ≤ ε) :
    |(𝔼 b, f b) - 𝔼 b, g b| ≤ ε := by
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le ..).trans (Finset.expect_le Finset.univ_nonempty
    (fun b _ => h b))

private lemma splice_step (F : (A → I) → ℝ)
    {B : Type*} [Fintype B] [Nonempty B] (f : B → A → I) (σ : Equiv.Perm B) (p : A → Bool)
    (hs : let h := fun b => splice p (f Classical.ofNonempty) (f b)
      ∀ b, |(F (splice p (f b) (h (σ b))) + F (splice p (h (σ b)) (f b))) -
        (F (f b) + F (h (σ b)))| ≤ ε) :
    |(𝔼 b, F (splice p (f b) (f (σ b)))) - 𝔼 b, F (f b)| ≤ ε := by
  let h (b : B) := splice p (f Classical.ofNonempty) (f b)
  have he : (𝔼 b, F (h (σ b))) = 𝔼 b, F (h b) :=
    Fintype.expect_equiv σ _ _ (fun _ => rfl)
  rw [← add_sub_add_right_eq_sub _ _ (𝔼 b, F (h b))]
  nth_rw 2 [← he]
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  apply mean_close
  intro b
  have h₁ : splice p (f b) (h (σ b)) = splice p (f b) (f (σ b)) := by
    funext a; cases hp : p a <;> simp [splice, h, hp]
  have h₂ : splice p (h (σ b)) (f b) = h b := by
    funext a; cases hp : p a <;> simp [splice, h, hp]
  rw [← h₁, ← h₂]; exact hs b

open scoped Fin.CommRing

/-- Row after activating the first `k` bits of a cyclic rotation. -/
private def row {n : ℕ} [NeZero n] (e : A ≃ Fin n) (f : A → I)
    (k : ℕ) (i : Fin n) (a : A) : I :=
  f (e.symm (i + (((e a).val % 2^k : ℕ) : Fin n)))

private lemma row_next {n : ℕ} [NeZero n] (e : A ≃ Fin n) (f : A → I) (k : ℕ) :
    ∃ (σ : Equiv.Perm (Fin n)) (p : A → Bool), ∀ i,
      row e f (k+1) i = splice p (row e f k i) (row e f k (σ i)) := by
  let b a := (e a).val / 2^k % 2
  refine ⟨Equiv.addRight ((2^k : ℕ) : Fin n), fun a => b a == 1, fun i => ?_⟩
  funext a
  rw [row, pow_succ, Nat.mod_mul]
  rw [show (e a).val / 2^k % 2 = b a from rfl]
  have hb : b a = 0 ∨ b a = 1 := by unfold b; omega
  rcases hb with h | h
  · simp [splice, row, h]
  · simp [splice, row, h]
    rw [← add_assoc, add_right_comm i]

public theorem pack_support [Fintype A] [Nonempty A] (f : A → I) :
    ∃ S : Finset (A → I),
      S.card ≤ 2 * (Fintype.card A + 1)*Fintype.card A + 1 ∧
      f ∈ S ∧ (∀ a, (fun _ => f a) ∈ S) ∧
      ∀ (F : (A → I) → ℝ) (ε : ℝ),
      (∀ σ : Equiv.Perm A, (fun a => f (σ a)) ∈ S →
        |F (fun a => f (σ a)) - F f| ≤ ε) →
      (∀ p g h, g ∈ S → h ∈ S → splice p g h ∈ S → splice p h g ∈ S →
        |(F (splice p g h) + F (splice p h g)) - (F g + F h)| ≤ ε) →
      |F f - 𝔼 a, F (fun _ => f a)| ≤ ((Nat.clog 2 (Fintype.card A) : ℝ) + 1)*ε := by
  classical
  let n := Fintype.card A
  let : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let e : A ≃ Fin n := Fintype.equivFin A
  choose σ p hs using row_next e f
  let h (k : ℕ) (i) := splice (p k) (row e f k Classical.ofNonempty) (row e f k i)
  let k := Nat.clog 2 n
  let J := (Finset.range (k+1)) ×ˢ (Finset.univ (α := Fin n))
  let S := insert f (J.image (Function.uncurry (row e f)) ∪ J.image (Function.uncurry h))
  have R {j} (l : j ≤ k) (i) : row e f j i ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(j,i), by simp [J,Nat.lt_succ_of_le l], rfl⟩))

  have H {j} (l : j ≤ k) (i) : h j i ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(j,i), by simp [J,Nat.lt_succ_of_le l], rfl⟩))
  refine ⟨S, ?_, Finset.mem_insert_self .., ?_, ?_⟩
  · refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
    refine ((Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le
      Finset.card_image_le)).trans ?_
    have kn : k ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self).le
    simpa [J,n, two_mul, add_mul] using Nat.add_le_add
      (Nat.mul_le_mul_right n (Nat.succ_le_succ kn))
      (Nat.mul_le_mul_right n (Nat.succ_le_succ kn))
  · intro a
    have e0 : (fun _ => f a) = row e f 0 (e a) := by funext b; simp [row, Nat.mod_one]
    rw [e0]; exact R (Nat.zero_le _) _
  intro F ε hp hu
  let c := 𝔼 a, F (fun _ => f a)
  let r (k) := 𝔼 i, F (row e f k i)
  have hr (k : ℕ) (l : k ≤ Nat.clog 2 n) : |r k - c| ≤ k*ε := by
    induction k with
    | zero =>
      have hz : r 0 = c := by
        apply Fintype.expect_equiv e.symm
        intro i; congr 1; funext a; simp [row, Nat.mod_one]
      simp [hz]
    | succ k ih =>
      rw [Nat.cast_succ, add_comm (k : ℝ), add_mul, one_mul]
      apply (abs_sub_le _ (r k) _).trans
      apply add_le_add _ (ih (Nat.le_of_succ_le l))
      simp only [r, hs k]
      apply splice_step
      intro _ b
      refine hu _ _ (h k (σ k b)) (R (Nat.le_of_succ_le l) b)
        (H (Nat.le_of_succ_le l) _) ?_ ?_
      · convert R l b using 1
        rw [hs k b]; funext a; cases e : p k a <;> simp [splice,h,e]
      · convert H (Nat.le_of_succ_le l) b using 1
        funext a; cases e : p k a <;> simp [splice,h,e]
  have hk : n ≤ 2^k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  rw [add_mul, one_mul, add_comm _ ε]
  apply (abs_sub_le _ (r k) _).trans
  apply add_le_add _ (hr k le_rfl)
  rw [abs_sub_comm, ← Fintype.expect_const (ι := Fin n) (F f)]
  apply mean_close
  intro i
  let σ : Equiv.Perm A := e.trans ((Equiv.addLeft i).trans e.symm)
  have he : row e f k i = fun a => f (σ a) := by
    funext a
    rw [row, Nat.mod_eq_of_lt ((e a).isLt.trans_le hk), Fin.cast_val_eq_self]
    rfl
  rw [he]
  exact hp σ (he ▸ R le_rfl i)

end OAI.NumberTheory.RankCircuits.Pas
