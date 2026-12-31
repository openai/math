module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Size
public import OAI.NumberTheory.Langlands.LatticeModifications.Escape.TurnPlan.Turns

/-!
# Octaves: the finite turn plan
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (a : l.Rig)

abbrev Reed := (j : a.profile.Aux) × (a.astep j).UpperIdx

lemma card_reed : Fintype.card a.Reed ≤ S.spanCost := by
  refine le_trans ?_ (show S.clock.totalDim ≤ S.spanCost by unfold spanCost; omega)
  exact (a.arr.totalDim_eq ▸ by
    show Fintype.card a.Reed ≤ _
    unfold Reed Profile.totalDim
    rw [Fintype.card_sigma,Fintype.sum_sum_type]
    simp only [Step.card_upperIdx]
    exact Nat.le_add_left .. :
      Fintype.card a.Reed ≤ a.arr.clock.totalDim)

lemma card_key : Fintype.card a.Key ≤ 3 * S.rounds := by
  have hc (i) : Fintype.card (Cog S i) ≤ S.rounds := by
    rw [← Nat.card_eq_fintype_card]
    exact le_trans (Nat.le_mul_of_pos_left _
      ((Nat.zero_le _).trans_lt S.digits_bound)) (S.cog_rounds i)
  change Fintype.card (((i : Bool) × Cog S i) ⊕ a.Reed) ≤ _
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.sum_bool,
    show 3 * S.rounds = S.rounds + S.rounds + S.rounds by omega]
  exact Nat.add_le_add (Nat.add_le_add (hc _) (hc _))
    (a.card_reed.trans (le_self_pow₀ S.span_ge (by decide)))

lemma key_nonempty : Nonempty a.Key := by
  have := S.hn
  obtain ⟨e⟩ := S.emb_nonempty
  refine ⟨.inl ⟨true,⟨(⟨0,by omega⟩,⟨S.n-1,by omega⟩), ?_⟩,e⟩⟩
  simp only [wt_std, ite_true, id_eq]
  split_ifs <;> omega

def width : a.Key → ℕ
  | .inl ⟨i,r,e⟩ => (a.mu i e r.i - a.mu i e r.j).toNat
  | .inr _ => 1

def brightKey : a.Key → Bool
  | .inl ⟨i,_⟩ => i
  | .inr _ => false

lemma mu_lt (i r e) : a.mu i e (Bands.Root.j (b:=std S.n i) r) < a.mu i e r.i := by
  rw [mu_apply,mu_apply]
  exact mul_lt_mul_of_pos_left r.2 (by exact_mod_cast a.pos e)

lemma width_pos (i) : 0 < a.width i := by
  match i with
  | .inl ⟨d,r,e⟩ => rw [width]; have := a.mu_lt d r e; omega
  | .inr _ => exact Nat.succ_pos _

lemma twice_width (i) : 2 * a.width i ≤ S.rounds := by
  have hw : a.width i ≤ 2 * S.spanCost := by
    match i with
    | .inl ⟨d,r,e⟩ =>
      rw [width, ← a.weight_hi]
      have := abs_le.mp (a.abs_weight d (a.hi d) e r.i)
      have := abs_le.mp (a.abs_weight d (a.hi d) e r.j)
      have := S.legs_span
      omega
    | .inr _ =>
      have := S.span_ge
      rw [width]; omega
  refine (show 2 * a.width i ≤ 4 * S.spanCost by omega).trans ?_
  refine le_trans ?_ (Nat.pow_le_pow_right S.span_ge (by decide : 2 ≤ 6))
  rw [sq]
  exact Nat.mul_le_mul_right _ (le_trans (by decide) S.span_bound)

lemma width_le (i) : a.width i ≤ S.rounds := by have := a.twice_width i; omega

abbrev Pitch := (i : a.Key) × Fin (a.width i)

def octave : TurnPlan a.Key a.Pitch where
  K := S.rounds
  hk := S.rounds_ge
  dir d := d.1
  batch d := if a.brightKey d.1 then d.2.val else 0
  micro d := d.2.val
  batch_lt d := by split; exact d.2.isLt.trans_le (a.width_le _); exact S.rounds_ge
  micro_lt d := d.2.isLt.trans_le (a.width_le _)
  start d := if a.brightKey d.1 then (a.width d.1 - (d.2.val : ℝ))/(2*a.width d.1) else 1/2
  low d := by
    have hw : (d.2.val : ℝ) + 1 ≤ a.width d.1 := by exact_mod_cast d.2.isLt
    have h2 : 2 * (a.width d.1 : ℝ) ≤ S.rounds := by exact_mod_cast a.twice_width d.1
    split
    · rw [← mul_div_assoc,le_div_iff₀ (by linarith),one_mul]
      exact h2.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    · linarith
  high d := by
    have : (0 : ℝ) < a.width d.1 := by exact_mod_cast a.width_pos d.1
    split
    · rw [div_le_iff₀ (by positivity)]; linarith
    · exact le_rfl

lemma octave_K : a.octave.K = S.rounds := rfl

lemma discount_big (hs : S.Strong p) :
    (a.octave.K : ℝ)^3 / (p.val - 1) < TurnPlan.discount a.Key := by
  have := a.key_nonempty
  have hq : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  rw [octave_K,TurnPlan.discount,div_div,
    div_lt_div_iff₀ (by linarith) (by positivity), one_mul, lt_sub_iff_add_lt]
  norm_cast
  refine lt_of_le_of_lt ?_ hs
  have := S.span_bound
  calc
    _ ≤ S.rounds ^ 3 * (2 * (3 * S.rounds)) + 1 := by gcongr; exact a.card_key
    _ ≤ 7 * S.rounds ^ 4 := by nlinarith [one_le_pow₀ (n:=4) S.rounds_ge]
    _ ≤ S.spanCost * S.rounds ^ 4 := by gcongr; omega
    _ = S.spanCost ^ 25 := by unfold rounds; ring
    _ ≤ _ := Nat.pow_le_pow_right S.span_ge (by decide)

lemma rounds_cube (S : FieldSetup F) {p : Nat.Primes} (hs : S.Strong p) :
    8 * (S.rounds : ℝ)^3 < p.val := by
  norm_cast
  refine lt_of_le_of_lt ?_ hs
  calc
    _ ≤ S.spanCost * S.rounds ^ 3 := by
        gcongr
        exact le_trans (by decide) S.span_bound
    _ = S.spanCost ^ 19 := by unfold rounds; ring
    _ ≤ _ := Nat.pow_le_pow_right S.span_ge (by decide)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
