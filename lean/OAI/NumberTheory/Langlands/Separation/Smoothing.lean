module

public import OAI.NumberTheory.Langlands.Score.ArrayMotion
public import OAI.NumberTheory.Langlands.Separation.ListSeed
import OAI.NumberTheory.Langlands.Score.NormalizedBounds

/-!
# Smoothing an approximately invariant flag

Penalize squared norm + cost budget consumed. Any generator of
cost c can consume c more, forcing small movements via midpoint.
This replaces random walks and circumcenter arguments in P1.

Also provides a word-ball counting lemma for mutually commuting
blocks and two levels of costs (slot and table gates).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Separation

open Score

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
  {E : C} {I : Type*} [Finite I]

def Cheap {G : Type*} [Mul G] (B : ℕ → Finset G) (c : ℕ) (g : G) : Prop :=
  0 < c ∧ ∀ k, ∀ h ∈ B k, g * h ∈ B (k+c)

private lemma approx_min (S : Set ℝ) (hb : BddBelow S) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, x ≤ y + 1 := by
  obtain ⟨x, hx, hx'⟩ := exists_lt_of_csInf_lt hne (lt_add_one (sInf S))
  exact ⟨x, hx, fun y hy => hx'.le.trans (by gcongr; exact csInf_le hb hy)⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem smooth {F : Score (Sb (copies I E))} (hf : F.InRange (-1) 1)
    {δ : ℝ} (hd : 0 ≤ δ) {B : ℕ → Finset (MatIso I I)}
    (hm : Monotone B) (h0 : 1 ∈ B 0) {b : ℕ}
    (h : ∀ g ∈ B b, F.moved2 g ≤ δ) :
    ∃ G : Score (Sb (copies I E)), G.InRange (-1) 1 ∧ G.nd2 F ≤ δ ∧
      ∀ c g, Cheap B c g → G.moved2 g ^ 2 * b ≤ 16 * (c:ℝ) := by
  let ok (k : ℕ) (G : Score (Sb (copies I E))) :=
    G.InRange (-1) 1 ∧ ∀ n, n+k ≤ b → ∀ g ∈ B n, G.nd2 (g.act F) ≤ δ
  let p (k : ℕ) (G : Score (Sb (copies I E))) := G.nd2 0 ^ 2 * (b:ℝ) + 3 * k
  let S : Set ℝ := {x | ∃ k G, ok k G ∧ p k G = x}
  have sf : p 0 F ∈ S := ⟨0, F, ⟨hf, fun n hn g hg => h g (hm (by omega : n ≤ b) hg)⟩, rfl⟩
  have hb : BddBelow S := by
    use 0
    rintro _ ⟨k, G, -, rfl⟩
    unfold p
    positivity
  obtain ⟨_, ⟨k, G, ⟨hg, hdist⟩, rfl⟩, hmin⟩ := approx_min S hb ⟨_, sf⟩
  refine ⟨G, hg, ?_, ?_⟩
  · have hf2 : F.nd2 0 ^ 2 * (b:ℝ) ≤ b := by
      apply mul_le_of_le_one_left (by positivity)
      exact pow_le_one₀ (nd2_nonneg ..) (hf.nd2_zero_le zero_le_one)
    have hk : 3 * k ≤ b + 1 := by
      have h' := hmin _ sf
      unfold p at h'
      norm_num only [Nat.cast_zero] at h'
      exact_mod_cast show 3 * (k:ℝ) ≤ b + 1 by
        linarith [show 0 ≤ G.nd2 0 ^ 2 * (b:ℝ) by positivity]
    simpa using hdist 0 (by omega) 1 h0
  intro c g hc
  let H := g.symm.act G
  have hh := hg.act g.symm
  have q : (0:ℝ) ≤ 1/2 := by norm_num
  have cmp := fun (Z : Score (Sb (copies I E))) (hz : Z.L2) =>
    nd2_sq_combo_le hg.l2 hh.l2 hz q q (by norm_num)
  let Y := G.scale (1/2) + H.scale (1/2)
  have hy : ok (k+c) Y := by
    refine ⟨?_, ?_⟩
    · convert (hg.scale q).add (hh.scale q) using 1 <;> norm_num
    intro n hn a ha
    have i := hdist n (by omega) a ha
    have j : H.nd2 (a.act F) ≤ δ := by
      rw [← g.nd2_act, show g.act H = G from g.act_symm_act _, ← MatIso.mul_act]
      exact hdist (n+c) (by omega) _ (hc.2 n a ha)
    apply le_of_sq_le_sq _ hd
    refine (cmp _ (hf.l2.act a)).trans ?_
    linarith [pow_le_pow_left₀ (nd2_nonneg ..) i 2,
      pow_le_pow_left₀ (nd2_nonneg ..) j 2, sq_nonneg (G.nd2 H)]
  have i := hmin _ ⟨_, _, hy, rfl⟩
  have j := mul_le_mul_of_nonneg_right (cmp 0 n_l2_zero) (Nat.cast_nonneg (α := ℝ) b)
  have h0' : H.nd2 0 = G.nd2 0 := by
    simp [H, MatIso.act]
  change (g.symm.act G).nd2 0 = _ at h0'
  rw [h0'] at j
  unfold p at i
  rw [Nat.cast_add] at i
  rw [← moved2_symm, moved2]
  linarith only [i, j, show (1:ℝ) ≤ c by exact_mod_cast hc.1]

section Words

variable {R G : Type*} [Monoid G] (A : R → Bool → Finset G) (d : Bool → ℕ)

private inductive Run : List R → ℕ → G → Prop where
  | done (n) : Run [] n 1
  | skip {l n g} (i : R) : Run l n g → Run (i :: l) (n+1) g
  | step {l n g i x} (a : Bool) : x ∈ A i a → Run (i :: l) n g →
      Run (i :: l) (n + (d a + 1)) (x*g)

variable {A d}

private theorem run_one (l : List R) : Run A d l l.length 1 := by
  induction l with
  | nil => exact .done _
  | cons i _ ih => exact .skip i ih

private theorem run_more {l n g} (w : Run A d l n g) (k : ℕ) : Run A d l (n+k) g := by
  induction w with
  | done => exact .done _
  | skip i _ ih => rw [add_right_comm]; exact .skip i ih
  | step a hx _ ih => rw [add_right_comm]; exact .step a hx ih

private theorem run_add {l n g} (w : Run A d l n g)
    (hc : ∀ i j, i ≠ j → ∀ a b, ∀ x ∈ A i a, ∀ y ∈ A j b, Commute x y)
    (i : R) (hi : i ∈ l) (a : Bool) (x : G) (hx : x ∈ A i a) :
    Run A d l (n + (d a + 1)) (x*g) := by
  induction w with
  | done => simp at hi
  | skip j w ih =>
    rcases List.mem_cons.mp hi with rfl|h
    · exact .step a hx (.skip _ w)
    rw [add_right_comm]; exact .skip j (ih h)
  | @step l n g j y b hy w ih =>
    by_cases h : i = j
    · subst j; exact .step a hx (.step b hy w)
    rw [add_right_comm, (hc i j h a b x hx y hy).left_comm]
    exact .step b hy (ih hi)

private theorem run_nil {n g} (w : Run A d [] n g) : g = 1 := by cases w; rfl

private theorem run_cons {i l n g} (w : Run A d (i::l) n g) :
    (∃ k, n = k+1 ∧ Run A d l k g) ∨
      ∃ a k, n = k+(d a + 1) ∧ ∃ x ∈ A i a,
        ∃ h, Run A d (i::l) k h ∧ x*h = g := by
  cases w with
  | skip _ h => exact .inl ⟨_, rfl, h⟩
  | step a hx w => exact .inr ⟨a, _, rfl, _, hx, _, w, rfl⟩

private theorem run_cover (ha : ∀ i a, (A i a).card ≤ 2 ^ d a)
    (l : List R) (n : ℕ) :
    ∃ s : Finset G, s.card ≤ 4^n ∧ ∀ g, Run A d l n g → g ∈ s := by
  classical
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil =>
      exact ⟨{1}, by simp only [Finset.card_singleton]; exact (by positivity : 0 < 4^n),
        fun g h => Finset.mem_singleton.mpr (run_nil h)⟩
    | cons i l =>
      cases n with
      | zero =>
        refine ⟨∅, by simp, fun g h => ?_⟩
        rcases run_cons h with ⟨k,hk,-⟩|⟨a,k,hk,-⟩ <;> omega
      | succ n =>
        have aux (a) : ∃ s : Finset G, s.card ≤ 4^n ∧
            ∀ k, n+1 = k+(d a+1) → ∀ x ∈ A i a,
              ∀ h, Run A d (i::l) k h → x*h ∈ s := by
          by_cases hn : d a ≤ n
          · let k := n - d a
            obtain ⟨s, hc, hs⟩ := ih k (by omega) (i::l)
            refine ⟨Finset.image₂ (· * ·) (A i a) s, ?_, ?_⟩
            · calc
                _ ≤ (A i a).card * s.card := Finset.card_image₂_le ..
                _ ≤ 4^d a * 4^k := Nat.mul_le_mul
                  ((ha i a).trans (Nat.pow_le_pow_left (by decide) _)) hc
                _ = _ := by rw [← pow_add, show d a + k = n by omega]
            intro j hj x hx h w
            obtain rfl : j = k := by omega
            exact Finset.mem_image₂_of_mem hx (hs h w)
          exact ⟨∅, by simp, fun k hk => by omega⟩
        choose s hc hs using aux
        obtain ⟨t, hc', ht⟩ := ih n (by omega) l
        refine ⟨t ∪ (s false ∪ s true), ?_, ?_⟩
        · refine (Finset.card_union_le ..).trans ?_
          rw [pow_succ]
          linarith [Finset.card_union_le (s false) (s true), hc false, hc true]
        intro g h
        rw [Finset.mem_union, Finset.mem_union]
        rcases run_cons h with ⟨k, hk, w⟩|⟨a, k, hk, x, hx, y, w, rfl⟩
        · obtain rfl : k = n := by omega
          exact .inl (ht g w)
        have h' := hs a k hk x hx y w
        right
        cases a
        · left; exact h'
        · right; exact h'

variable (A d) [Fintype R]

theorem word_ball (ha : ∀ i a, (A i a).card ≤ 2 ^ d a)
    (hc : ∀ i j, i ≠ j → ∀ a b, ∀ x ∈ A i a, ∀ y ∈ A j b, Commute x y) :
    ∃ B : ℕ → Finset G, Monotone B ∧ 1 ∈ B 0 ∧
      (∀ n, (B n).card ≤ 2 ^ (2 * (Fintype.card R + n))) ∧
      ∀ i a, ∀ x ∈ A i a, Cheap B (d a + 1) x := by
  classical
  let l := (Finset.univ : Finset R).toList
  choose s hs hw using (fun n => run_cover ha l (l.length + n))
  let B n := (s n).filter (Run A d l (l.length + n))
  have mem n x : x ∈ B n ↔ Run A d l (l.length + n) x :=
    Finset.mem_filter.trans (and_iff_right_of_imp (hw n x))
  refine ⟨B, ?_, (mem _ _).mpr (run_one l), ?_, ?_⟩
  · rintro n m h x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [mem, ← add_assoc]
    exact run_more ((mem _ _).mp hx) _
  · intro n
    refine (Finset.card_filter_le ..).trans ?_
    rw [pow_mul]
    simpa [l] using hs n
  intro i a x hx
  refine ⟨by omega, fun n y hy => ?_⟩
  rw [mem, ← add_assoc]
  exact run_add ((mem _ _).mp hy) hc i (by simp [l]) a x hx

end Words

private theorem switch_close [Nonempty I] {F G : Score (Sb (copies I E))}
    (hf : F.L2) (hg : G.L2) : |F.switch - G.switch| ≤ 2 * F.nd2 G := by
  let e := Equiv.prodComm I I
  have i := abs_moved2_sub (hf.replicate I) (hg.replicate I) (MatIso.ofEquiv e.symm)
  simpa only [switch, tile_eq, moved2, MatIso.ofEquiv_act, nd2_replicate] using i

private theorem padding {a : ℝ} {m N : ℕ}
    (hN : 0 < N) (hm : N ≤ m) (ha : 24 ≤ a*N) :
    ((↑(4*(m/N+1)+1) : ℝ)+1) * 2 ≤ a*m := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < N)
  push_cast
  have i : (↑(m/N) : ℝ) * N ≤ m := by exact_mod_cast Nat.div_mul_le_self m N
  linarith [show (N:ℝ) ≤ m by exact_mod_cast hm,
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) m), Nat.cast_nonneg (α := ℝ) m]

/-- Get small motions on a plain list, together with many motions satisfying
the sharper scale estimate. -/
theorem WeakAt.smooth_seed {R : Type*} [Fintype R] {I : Type} [Finite I]
    {s δ a : ℝ} {m N : ℕ} (h : WeakAt C s δ a m) (hd : 0 < δ)
    (hN : 0 < N) (hm : N ≤ m) (ha : 24 ≤ a*N)
    (hi : Nat.card I = 2^m) (hr : Fintype.card R * N ≤ m)
    {l : Finset (MatIso I I)} (hl : l.card ≤ 2 ^ (4*(m/N+1)))
    (A : R → Bool → Finset (MatIso I I)) (d : Bool → ℕ)
    (hA : ∀ i a, (A i a).card ≤ 2 ^ d a)
    (hc : ∀ i j, i ≠ j → ∀ a b, ∀ x ∈ A i a, ∀ y ∈ A j b, Commute x y) :
    ∃ E : C, ∃ F : Score (Sb (copies I E)),
      GoodSeed (s - 4*δ) F ∧ (∀ g ∈ l, F.moved2 g ≤ 6*δ) ∧
        ∀ i a, ∀ g ∈ A i a, F.moved2 g ^ 2 * m ≤ 16 * N * (↑(d a) + 1 : ℝ) := by
  classical
  have : Nonempty I := Nat.card_pos_iff.mp (by rw [hi]; positivity) |>.1
  obtain ⟨B, hmon, h0, hcard, hcheap⟩ := word_ball A d hA hc
  let b := m/N+1
  have hsize : (l ∪ B b).card ≤ 2 ^ (4*b+1) := by
    have hr' := (Nat.le_div_iff_mul_le hN).mpr hr
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le ..).trans (add_le_add hl ((hcard b).trans
      (Nat.pow_le_pow_right (by decide) (by omega))))
  obtain ⟨E, G, hg, hG⟩ := h.list_seed hd (padding hN hm ha) hi _ hsize
  obtain ⟨F, hf, hfg, hF⟩ := smooth hg.range (δ := 2*δ) (by positivity)
    hmon h0 (b := b) (fun g z => hG g (Finset.mem_union_right _ z))
  refine ⟨E, F, ⟨hg.pos, hf, ?_⟩, ?_, ?_⟩
  · linarith [(abs_le.mp (switch_close hf.l2 hg.range.l2)).1, hg.switch]
  · intro g z
    have j : G.moved2 g ≤ 2*δ := hG g (Finset.mem_union_left _ z)
    linarith [(abs_le.mp (abs_moved2_sub hf.l2 hg.range.l2 g)).2]
  intro i p g z
  have j := hF _ _ (hcheap i p g z)
  push_cast at j
  have k : (m:ℝ) ≤ b * N := by
    exact_mod_cast (Nat.lt_mul_div_succ m hN).le.trans (Nat.mul_comm ..).le
  calc
    _ ≤ F.moved2 g ^ 2 * b * N := by rw [mul_assoc]; gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right j (Nat.cast_nonneg (α := ℝ) N)]

end OAI.NumberTheory.Langlands.Separation
