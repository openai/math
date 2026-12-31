module

public import OAI.NumberTheory.Langlands.Separation.Primitive
import OAI.NumberTheory.Langlands.Separation.Minimax
import OAI.NumberTheory.Langlands.ArrayPack
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# A list of seed requests from one

Stack a weighted list into repetitions of the array; displacement tests
then bound **average squared displacement**. To deduce simultaneous
bounds we mix using auxiliary direct sums; costs times length are additive.
This is the convex separation method of P1 measurements mixing (here with
strict inequality and rounding; no exact rescaling needed).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
  {I : Type} [Finite I] {E : C} {s δ : ℝ}

structure GoodSeed (s : ℝ) (F : Score (Sb (copies I E))) : Prop where
  pos : 0 < len C E
  range : F.InRange (-1) 1
  switch : s ≤ F.switch

/-- Seed on `I` for each list with a small bit budget. -/
def ListSeed (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    (I : Type) [Finite I] (s ε : ℝ) (b : ℕ) : Prop :=
  ∀ l : Finset (MatIso I I), l.card ≤ 2^b →
    ∃ E : C, ∃ F : Score (Sb (copies I E)),
      GoodSeed s F ∧ ∀ g ∈ l, F.nd2 (g.act F) ≤ ε

variable [Nonempty I]

open Score

private theorem mix_seed {J : Type} [Fintype J] [Nonempty J] {X : J → C}
    (F : ∀ j, Score (Sb (copies I (X j)))) (hf : ∀ j, GoodSeed s (F j)) (c : ℝ) :
    GoodSeed s (mix F) ∧ ∀ g : MatIso I I,
      len C (bipro X) * ((mix F).nd2 (g.act (mix F))^2 - c) =
      ∑ j, len C (X j) * ((F j).nd2 (g.act (F j))^2 - c) := by
  have hL j := (hf j).range.l2
  have hp : 0 < len C (bipro X) := by
    rw [Length.apply_bipro]
    exact Finset.sum_pos (fun j _ => (hf j).pos) Finset.univ_nonempty
  have hmul (v : J → ℝ) :
      len C (bipro X) * (∑ j, len C (X j) / len C (bipro X) * v j) =
        ∑ j, len C (X j) * v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
  refine ⟨⟨hp, ?_, ?_⟩, fun g => ?_⟩
  · unfold mix
    apply InRange.mapScore
    exact (inRange_direct _).mpr (fun j => (hf j).range)
  · have hnon : 0 ≤ (mix F).switch := nd2_nonneg ..
    rcases le_total s 0 with h|h; · exact h.trans hnon
    apply le_of_sq_le_sq _ hnon
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [switch_mix_sq hL, hmul, Length.apply_bipro, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h (hf j).switch _) (hf j).pos.le
  · have hG (j) : (g.act (F j)).L2 := (hL j).mapScore _
    rw [MatIso.act_mix, nd2_mix_sq hL hG, mul_sub, hmul, Length.apply_bipro, Finset.sum_mul]
    simp only [mul_sub, Finset.sum_sub_distrib]

variable {K : Type} [Fintype K] (g : K → MatIso I I)

private def Costs (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    (s c : ℝ) : Set (K → ℝ) :=
  {x | ∃ E : C, ∃ F : Score (Sb (copies I E)), GoodSeed s F ∧
    ∀ k, x k = len C E * (F.nd2 ((g k).act F)^2 - c)}

omit [Fintype K] in
private theorem costs_add (c : ℝ) (x) (hx : x ∈ Costs g C s c) (y) (hy : y ∈ Costs g C s c) :
    x + y ∈ Costs g C s c := by
  obtain ⟨E,F,hf,hx⟩ := hx
  obtain ⟨E',F',hf',hy⟩ := hy
  let X : Bool → C | false => E | true => E'
  let G : ∀ j, Score (Sb (copies I (X j))) | false => F | true => F'
  obtain ⟨h,h'⟩ := mix_seed G (s := s) (by intro j; cases j; exact hf; exact hf') c
  refine ⟨_, _, h, fun k => ?_⟩
  rw [h', Fintype.sum_bool, Pi.add_apply, hx, hy]
  exact add_comm ..

variable [Nonempty K]

private theorem mults (w : K → ℝ) (hn : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (N : ℕ) (hN : Fintype.card K * 2 ≤ N) :
    ∃ n : K → ℕ, ∑ i, n i = N ∧ ∀ i, (N : ℝ) / 2 * w i ≤ n i := by
  classical
  let a i := ⌈(N : ℝ) / 2 * w i⌉₊
  have ha : ∑ i, a i ≤ N := by
    have h : (∑ i, (a i : ℝ)) ≤ N := calc
      _ ≤ ∑ i, ((N : ℝ) / 2 * w i + 1) := Finset.sum_le_sum fun i _ =>
        (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (hn i))).le
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw]
        simp
        have : (Fintype.card K : ℝ) * 2 ≤ N := by exact_mod_cast hN
        linarith
    exact_mod_cast h
  let i₀ : K := Classical.ofNonempty
  refine ⟨fun i => a i + (if i = i₀ then N - ∑ i, a i else 0), ?_, fun i => ?_⟩
  · simp [Finset.sum_add_distrib, Nat.add_sub_cancel' ha]
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right ..))

variable {a : ℝ} {m k : ℕ}

omit [Nonempty I] in
private theorem weak_weighted (h : WeakAt C s δ a m) (hk : (2:ℝ)^k ≤ a * m)
    (hm : Nat.card I = 2^m) (hK : Fintype.card K * 2 ≤ 2^(2^k))
    (w : K → ℝ) (hn : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) :
    ∃ E : C, ∃ F : Score (Sb (copies I E)), GoodSeed s F ∧
      ∑ i, w i * F.nd2 ((g i).act F)^2 ≤ 2 * δ^2 := by
  obtain ⟨n, hn, hn'⟩ := mults w hn hw _ hK
  let N := 2^(2^k)
  let J := Σ i, Fin (n i)
  have hJ : Nat.card J = N := by
    simpa [J, Nat.card_eq_fintype_card, Fintype.card_sigma] using hn
  have hp : (0:ℝ) < N := by unfold N; positivity
  let e := Equiv.refl (J × I)
  obtain ⟨E,hE,F,hF,hF',hd⟩ := h k hk I J hm hJ
    ((MatIso.blocksProd (fun j : J => g j.1)).pull e e)
  have hd2 := pow_le_pow_left₀ (nd2_nonneg ..) hd 2
  have hi (j : J) : ((g j.1).act F).L2 := hF.l2.mapScore _
  rw [show F.replicate J = packProd (fun _ => F) e from (packProd_const ..).symm,
    MatIso.blocksProd_act_packProd, nd2_packProd_sq (fun _ => hF.l2) hi, hJ,
    div_le_iff₀ hp] at hd2
  refine ⟨E,F,⟨hE,hF,hF'⟩, ?_⟩
  apply (mul_le_mul_iff_right₀ (half_pos hp)).mp
  rw [Finset.mul_sum, show (N : ℝ) / 2 * (2 * δ^2) = δ^2 * N from by ring]
  refine le_trans ?_ hd2
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hn' i) (sq_nonneg _)

private theorem weak_simul (h : WeakAt C s δ a m) (hδ : 0 < δ)
    (hk : (2:ℝ)^k ≤ a * m) (hm : Nat.card I = 2^m)
    (hK : Fintype.card K * 2 ≤ 2^(2^k)) :
    ∃ E : C, ∃ F : Score (Sb (copies I E)), GoodSeed s F ∧
      ∀ i, F.nd2 ((g i).act F) ≤ 2 * δ := by
  obtain ⟨x,⟨E,F,hF,hx⟩,hx'⟩ := additive_minimax (Costs g C s ((2*δ)^2)) (costs_add g _)
    (fun w hn hw => by
      obtain ⟨E,F,hF,ht⟩ := weak_weighted g h hk hm hK w hn hw
      refine ⟨_, ⟨E,F,hF,fun _ => rfl⟩, ?_⟩
      simp_rw [mul_left_comm _ (len C E), ← Finset.mul_sum]
      apply mul_neg_of_pos_of_neg hF.pos
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw]
      nlinarith)
  refine ⟨E,F,hF,fun i => le_of_sq_le_sq ?_ (by positivity)⟩
  have hi := hx' i
  rw [hx] at hi
  exact (sub_neg.mp (neg_of_mul_neg_right hi hF.pos.le)).le

omit [Nonempty I] in
theorem WeakAt.list_seed (h : WeakAt C s δ a m) (hδ : 0 < δ)
    {b : ℕ} (hb : ((b:ℝ) + 1) * 2 ≤ a * m)
    (hm : Nat.card I = 2^m) : ListSeed C I s (2 * δ) b := by
  classical
  let k := Nat.log 2 (b+1) + 1
  have hk : (2:ℝ)^k ≤ a * m := by
    refine le_trans ?_ hb
    unfold k
    rw [pow_succ]
    gcongr
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero b)
  have hk' : b+1 < 2^k := Nat.lt_pow_succ_log_self (by decide) _
  have : Nonempty I := (Nat.card_pos_iff.mp (by rw [hm]; positivity)).1
  intro l hl
  let g : Option l → MatIso I I := (Option.elim · 1 Subtype.val)
  have hK : Fintype.card (Option l) * 2 ≤ 2^(2^k) := by
    simp only [Fintype.card_option, Fintype.card_coe]
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) (show b+2 ≤ _ from hk'))
    rw [pow_add]; have : 0 < 2^b := by positivity
    omega
  obtain ⟨E,F,hf,hd⟩ := weak_simul g h hδ hk hm hK
  exact ⟨E,F,hf, fun x hx => hd (some ⟨x,hx⟩)⟩

end OAI.NumberTheory.Langlands.Separation
