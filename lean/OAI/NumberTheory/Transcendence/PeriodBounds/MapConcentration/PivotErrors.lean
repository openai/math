module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.Counting
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Noisy pivots

Extracting an interpolable submatrix from a lower bound
on the number of colors needed. Adjoin pure-noise columns;
this makes small-loss pivoting in the sense of MatrixApprox.Factor
supply explicit small interpolation coefficients on many exists_interpolable_rows.

Part of MapConcentration (map concentration). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration

open Budget MatrixApprox

variable {B : Budget} {E J T K : Type} [NormedField E]

/-- If few columns are selected, to each selected signal column
we can assign an uncovered row. -/
private theorem assign [Fintype K] [Fintype J]
    (P : K → Prop) (col : K → T ⊕ J)
    (hP : ∀ k, P k ↔ ∃ t, col k = .inl t)
    (h : Fintype.card K ≤ Fintype.card J) :
    ∃ row : {k // P k} ↪ J, ∀ i k, col k ≠ .inr (row i) := by
  classical
  have : ∀ k : {k // ¬ P k}, ∃ j, col k.val = .inr j := by
    intro k
    cases e : col k.val with
    | inl t => exact (k.property ((hP _).mpr ⟨t, e⟩)).elim
    | inr j => exact ⟨_, rfl⟩
  choose j hj using this
  have hc : Fintype.card {k // P k} ≤ Fintype.card ↥((Set.range j)ᶜ) := by
    have := Fintype.card_range_le j
    rw [Fintype.card_compl_set]
    have := Fintype.card_subtype_compl P
    have := Fintype.card_subtype_le P
    omega
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨⟨fun i => r i, Subtype.val_injective.comp r.injective⟩, fun i k e => ?_⟩
  have hn : ¬ P k := by simp [hP, e]
  exact (r i).property ⟨⟨k, hn⟩, Sum.inr.inj ((hj _).symm.trans e)⟩

private theorem pivot [Fintype J] [Fintype T] (g : T → J → E) :
    ∃ (K : Type) (_ : Fintype K) (col : K → T) (a : T → K → E),
      Fintype.card K ≤ Fintype.card J ∧ (∀ t k, ‖a t k‖ ≤ 1) ∧
      ∀ t j, ∑ k, a t k * g (col k) j = g t j := by
  let A := Matrix.of (fun j t => g t j)
  obtain ⟨col, Y, e, hY, -⟩ := exists_interpolation (A := A) (Fintype.card_fin _)
  refine ⟨_, inferInstance, col, fun t k => Y k t, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin]; exact A.rank_le_card_height
  · intro t k
    simpa using hY k t
  · intro t j
    refine Eq.trans ?_ (Matrix.ext_iff.mpr e j t)
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- Select I rows and columns, with controlled interpolation;
simultaneously compress, costing proportional to #I. -/
private theorem noisy [Fintype T] [Fintype J] {D : ℕ}
    (hs : B.Scalars E) (hp : B.Palette E D) (hc : (Fintype.card J : ℝ) ≤ B 1)
    (g : T → J → E) (hg : ∀ t j, ‖g t j‖ ≤ 1) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (selected : I → T) (row : I → J) (c : I → I → E),
      (Fintype.card I : ℝ) ≤ B 1 ∧
      (∀ k i, B.OK 6 (c k i)) ∧
      (∀ k l, ∑ i, c k i * g (selected i) (row l) = if k = l then 1 else 0) ∧
      ∃ (N : Type) (_ : Fintype N) (p : T → N),
        (Fintype.card N : ℝ) ≤ (B D) ^ Fintype.card I ∧
        ∀ t u, p t = p u → ∀ j, B.OK (-2) (g t j - g u j) := by
  classical
  obtain ⟨b, hb, hl, hu⟩ := hs (-5)
  let G : T ⊕ J → J → E := Sum.elim g (fun i j => if i = j then b else 0)
  obtain ⟨K, iK, col, a, hK, ha, he⟩ := pivot G
  let P (k) := ∃ t, col k = .inl t
  obtain ⟨row, hr⟩ := assign P col (fun _ => Iff.rfl) hK
  choose sel hsel using (fun i : {k // P k} => show (∃ t, col i = .inl t) from i.property)
  have hKB := (Nat.cast_le (α := ℝ)).mpr hK |>.trans hc
  refine ⟨{k // P k}, inferInstance, inferInstance, sel, row,
    fun k i => b⁻¹ * a (.inr (row k)) i, ?_, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hKB
  · intro k i
    exact (OK.inv hl).mul (.unit (ha ..))
  · -- Each required delta by pivot expansion of noise.
    intro k l
    let j := Sum.inr (α := T) (row k)
    specialize he j (row l)
    have silent (i : {k // ¬ P k}) : G (col i) (row l) = 0 := by
      cases e : col i with
      | inl t => exact (i.property ⟨t, e⟩).elim
      | inr u =>
        change (if u = row l then b else 0) = 0
        exact ite_eq_right (by rintro rfl; exact hr l _ e)
    rw [← Fintype.sum_subtype_add_sum_subtype P,
      Finset.sum_eq_zero (fun i _ => show a j _ * _ = _ from mul_eq_zero_of_right _ (silent i)),
      add_zero] at he
    calc
      _ = b⁻¹ * ∑ i : {k // P k}, a j i * G (col i) (row l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsel, mul_assoc]; rfl
      _ = _ := by
        rw [he]
        simp [G, j, row.injective.eq_iff, hb]
  · -- Encode only the coordinates on selected signal columns.
    obtain ⟨M, iM, hM, p, hp⟩ := hp
    refine ⟨{k // P k} → M, inferInstance, fun t i => p (a (.inl t) i), ?_, ?_⟩
    · rw [Fintype.card_fun, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) hM _
    intro t u h j
    change B.OK _ (G (.inl t) j - G (.inl u) j)
    rw [← he, ← he (.inl u), ← Finset.sum_sub_distrib]
    refine OK.sum (F := E) (-3) hKB fun k => ?_
    rw [← sub_mul]
    cases e : col k with
    | inl v =>
      have close := hp _ _ (ha (.inl t) k) (ha (.inl u) k)
        (congrFun h ⟨k, v, e⟩)
      exact (close.mul (.unit (hg v j))).mono (by decide)
    | inr l =>
      have small : B.OK (-5) (G (.inr l) j) := by
        change B.OK _ (if l = j then b else 0)
        split
        · exact hu
        · exact .zero
      exact (((OK.unit (ha _ k)).sub (.unit (ha _ k))).mul small).mono (by decide)

/-- Noisy interpolation at an adaptively chosen resolution.
Given |A| messages, distinguishable through a range of L scales,
we find a list of exists_interpolable_rows of size at least log|A|/(L·D·rate) (D positive),
admitting stable interpolation by commonly rescaled differences. -/
public theorem exists_interpolable_rows {A : Type} [Fintype A] [Nonempty A]
    [Fintype J] {D : ℕ}
    (hs : B.Scalars E) (hp : B.Palette E D) (hc : (Fintype.card J : ℝ) ≤ B 1)
    (f : A → J → E) {L : ℕ} (hL : 0 < L) {r : ℤ}
    (h₀ : ∀ a b j, B.OK r (f a j - f b j))
    (h₁ : ∀ a b, (∀ j, B.OK (r - L) (f a j - f b j)) → a = b) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I),
      (Fintype.card I : ℝ) ≤ B 1 ∧
      (Fintype.card A : ℝ) ≤ ((B D) ^ Fintype.card I) ^ L ∧
      ∃ (χ : E), χ ≠ 0 ∧
      ∃ (a : I → A) (b : A) (row : I → J) (c : I → I → E),
        (∀ i j, ‖χ * (f (a i) j - f b j)‖ ≤ 1) ∧
        (∀ k i, B.OK 6 (c k i)) ∧
        ∀ k l, ∑ i, c k i * (χ * (f (a i) (row l) - f b (row l))) =
          if k = l then 1 else 0 := by
  obtain ⟨m, -, U, iU, hU, v, hv, hlower⟩ :=
    increment (fun l a b => ∀ j, B.OK (r - l) (f a j - f b j)) hL (by simpa) h₁
  let base : U := Classical.choice hU
  obtain ⟨χ, hχ, lo, hi⟩ := hs (m - r)
  let g (u : U) (j : J) := χ * (f (v u) j - f (v base) j)
  have hg u j : ‖g u j‖ ≤ 1 :=
    ((hi.mul (hv u base j)).mono (by omega)).le_one
  obtain ⟨I, iI, dI, a, row, c, hI, hcost, eq, N, iN, p, hN, hp'⟩ :=
    noisy hs hp hc g hg
  refine ⟨I, iI, dI, hI, ?_, χ, hχ, v ∘ a, v base, row, c,
    (fun i => hg (a i)), hcost, eq⟩
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hN L)
  rw [← Nat.cast_pow, Nat.cast_le]
  refine hlower N iN p ?_
  intro x y e j
  specialize hp' _ _ e j
  unfold g at hp'
  rw [← mul_sub, sub_sub_sub_cancel_right] at hp'
  have h := (OK.inv lo).mul hp'
  rw [inv_mul_cancel_left₀ hχ] at h
  exact h.mono (by omega)

end OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration
