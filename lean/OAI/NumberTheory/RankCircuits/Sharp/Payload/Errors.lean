module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Tokens

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


namespace Stage

variable [NumberField K] (s : Stage K)

abbrev Call := Row K × s.Key

def focus (j : s.Call) : Arch K := j.1.embedding

def t (j : s.Call) := 20*s.g + s.fare j.1 j.2

lemma precise (j) : 20*s.g ≤ s.t j :=
  le_add_of_nonneg_right (s.fare_nonneg ..)

def thin (j : s.Call) : Bool :=
  !s.soft && decide (s.fare j.1 j.2 ≤ 100*s.g)

lemma thin_iff (j) : s.thin j = true ↔ s.soft = false ∧ s.fare j.1 j.2 ≤ 100*s.g := by
  simp [thin]

lemma budget [IsTotallyComplex K] :
    ∑ j, exp (-(s.t j)) ≤ dim K * s.L * exp (-s.g) / 2 := by
  have hrow (v : Row K) : ∑ i, exp (-(s.t (v,i))) ≤ s.L * exp (-s.g)/2 := by
    simp only [t, neg_add, exp_add, ← Finset.mul_sum]
    calc
      _ ≤ exp (-(20*s.g)) * (s.L * exp s.g) :=
        mul_le_mul_of_nonneg_left (s.fares v) (exp_pos _).le
      _ = s.L * exp (-19*s.g) := by rw [mul_left_comm, ← exp_add]; ring_nf
      _ ≤ _ := by
        rw [mul_div_assoc]
        have : 2 * exp (-19*s.g) ≤ exp (-s.g) := soak (by linarith [s.huge])
        gcongr
        linarith
  rw [Fintype.sum_prod_type]
  apply (Finset.sum_le_sum (fun v _ => hrow v)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_div_assoc, ← mul_assoc]
  gcongr
  exact row_count

def margin (special : Bool) :=
  (s.L : ℝ) * (if s.soft && !special then s.C*s.g else exp (-s.g))

lemma useful (sp) : s.L * exp (-s.g) ≤ s.margin sp := by
  unfold margin
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split
  · apply (exp_le_one_iff.mpr (by linarith [s.g0])).trans
    exact one_le_mul_of_one_le_of_one_le (by linarith [s.largeC, s.hA]) (by linarith [s.huge])
  · exact le_rfl

lemma margin_pos (sp) : 0 < s.margin sp :=
  lt_of_lt_of_le (mul_pos (by exact_mod_cast s.lpos) (exp_pos _)) (s.useful sp)

def allowance (sp : Bool) (j : s.Call) :=
  tokError s.m s.A (s.t j) (sp || s.thin j)

lemma allowance_le (sp) (j : s.Call) :
    s.allowance sp j ≤
    s.margin sp / 2 - 10*s.g + 3*s.M * s.fare j.1 j.2 := by
  have hm : 0 < s.M := by linarith [s.hM]
  have hf := s.fare_nonneg j.1 j.2
  have hg := s.g0
  unfold allowance tokError
  split
  · have em : 2 * exp (-(s.t j)) ≤ exp (-s.g) := soak (by linarith [s.precise j, s.huge])
    have h := (mul_le_mul s.mL em (by positivity) (by positivity)).trans (s.useful sp)
    linarith [mul_nonneg hm.le hf, s.precise j]
  · rename_i notThin
    have hsp : sp = false := by cases sp <;> simp_all only [Bool.true_or, not_true_eq_false]
    have ha := s.A0
    have htg : s.g ≤ s.M*s.g := le_mul_of_one_le_left hg.le s.hM
    have hc : 100*s.M*s.g ≤ s.margin sp ∨ 100*s.g < s.fare j.1 j.2 := by
      cases hs : s.soft
      · right
        by_contra! he
        exact notThin (by rw [(s.thin_iff j).mpr ⟨hs,he⟩, Bool.or_true])
      · left
        simp [margin, hs, hsp]
        rw [M, mul_comm s.A, mul_left_comm, mul_assoc]
        gcongr
        linarith [s.largeC]
    calc
      _ ≤ (s.A * s.L) * s.t j := by
        have : 0 ≤ s.t j := by linarith [s.precise j]
        gcongr
        exact_mod_cast s.scale.lower
      _ = s.M * (20*s.g + s.fare j.1 j.2) := rfl
      _ ≤ _ := by
        rcases hc with h|h
        · linarith [mul_nonneg hm.le hf]
        · linarith [mul_le_mul_of_nonneg_left h.le hm.le, s.margin_pos sp]

def raw (e : s.Call → K) (v : Row K) :=
  ∑ i, s.coeff i * e (v,i)

lemma raw_half (e) (he : ∀ j, Half (e j)) (v) : Half (s.raw e v) :=
  Half.sum (fun i _ => (s.coeff_half i).mul (he _))

lemma raw_small [IsTotallyComplex K] (sp) (e : s.Call → K)
    (he : ∀ j, ‖s.focus j (e j)‖ ≤ exp (s.allowance sp j)) (σ : Arch K) :
    ‖σ (s.raw e (row σ))‖ ≤ s.L * exp (s.W + s.margin sp / 2 - 9*s.g) := by
  let z := s.W + s.margin sp / 2 - 10*s.g
  have bill (i) :
      ‖σ (s.coeff i * e (row σ,i))‖ ≤ exp z * exp (-(s.fare (row σ) i)) := by
    have hh := he (row σ,i)
    rw [focus, InfinitePlace.norm_embedding_eq] at hh
    change ‖σ _‖ ≤ _ at hh
    rw [map_mul, norm_mul]
    apply (mul_le_mul (s.coeff_small σ i) hh (norm_nonneg _) (exp_pos _).le).trans
    rw [← exp_add, ← exp_add, exp_le_exp]
    have h := s.allowance_le sp (row σ,i)
    have hM := le_mul_of_one_le_left (s.fare_nonneg (row σ) i) s.hM
    dsimp [z] at h ⊢
    linarith
  rw [raw, map_sum]
  apply (norm_sum_le_of_le _ (fun i _ => bill i)).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (s.fares _) (exp_pos z).le).trans_eq
  rw [mul_left_comm, ← exp_add]
  unfold z; ring_nf

end Stage

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
