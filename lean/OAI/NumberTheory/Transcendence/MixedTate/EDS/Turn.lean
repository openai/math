module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Decode

/-!
# Turning and translation operators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open CharTwo

variable {k : Type*} [Field k]
local notation "ℬ" => T k Bool
local notation "a" => X k false
local notation "b" => X k true
variable {P Q : T k Bool} {r q : ℕ}

/-- Translate each b if there are an odd number of a's to
its left (in characteristic two). -/
def turn : ℬ →ₗ[k] ℬ :=
  (LinearMap.applyₗ 1).comp
    (assign (((LinearMap.mulLeft k a).comp sigma.toLinearMap) : Module.End k ℬ)
      (LinearMap.mulLeft k b)).toLinearMap

lemma turn_eq (P) : turn P =
    assign (((LinearMap.mulLeft k a).comp sigma.toLinearMap) : Module.End k ℬ)
      (LinearMap.mulLeft k b) P 1 := rfl

@[simp] lemma turn_one : turn (1 : ℬ) = 1 := by simp [turn_eq]

@[simp] lemma turn_A (P) : turn (a*P) = a * sigma (turn P) := by
  rw [turn_eq,map_mul,assign_A]; rfl

@[simp] lemma turn_B (P) : turn (b*P) = b * turn P := by
  rw [turn_eq,map_mul,assign_B]; rfl

@[simp] lemma turn_a : turn a = a := by simpa using turn_A (1 : ℬ)
@[simp] lemma turn_b : turn b = b := by simpa using turn_B (1 : ℬ)

lemma Count.turned (h : Count r P) : Count r (turn P) := by
  refine h.image _ (fun w hw => ?_)
  subst r; clear h
  change Count _ _
  induction w with
  | nil => rw [W_nil,turn_one]; exact On.one rfl
  | cons i w ih =>
    rw [W_cons]
    cases i
    · rw [ca_a,turn_A]; exact ih.sigma_map.leftA
    · rw [ca_b,turn_B]; exact ih.leftB

lemma turn_mul (P Q : ℬ) (h : sigma (turn Q) = turn Q) :
    turn (P * Q) = turn P * turn Q := by
  induction P using induct_left with
  | letter i => cases i <;> simp [mul_assoc, *]
  | _ => simp [*,add_mul]

lemma turn_right_a (P) : turn (P*a) = turn P*a := by
  rw [turn_mul,turn_a]; simp

variable [CharP k 2]

lemma IsLie.diff (h : IsLie P) (s : k) : IsLie (D s P) := by
  have hx (i) : IsLie (D s (X k i)) := by
    cases i
    · rw [D_a]; exact .smul _ (.letter _)
    · rw [D_b]; exact .letter _
  induction h with
  | zero => rw [map_zero]; exact .zero
  | letter => exact hx _
  | add _ _ i j => rw [map_add]; exact i.add j
  | smul _ _ i => rw [map_smul]; exact i.smul _
  | @ad l P g i =>
    have e : D s ⁅X k l,P⁆ = ⁅D s (X k l), P⁆ + ⁅X k l,D s P⁆ := by
      simp only [br,map_add,D_mul]
      abel
    rw [e]; exact ((hx _).bracket g).add (i.ad _)

lemma turn_plusJ : turn (J+a) = J := by
  rw [J_eq,map_add,map_add,turn_A,turn_B,turn_a,turn_b,sigma_b,mul_add,mul_one,
    add_right_comm _ (b*a) a, CharTwo.add_cancel_right]

lemma turn_right_plusJ (P) : turn (P*(J+a)) = turn P*J := by
  rw [turn_mul, turn_plusJ]
  rw [turn_plusJ,sigma_J]

lemma turn_right_b (P) :
    turn (P*b) = turn P*b + (D 0 (turn P)+D 1 (turn P)) := by
  induction P using induct_left with
  | one => simp
  | add => simp only [add_mul,map_add, *]; abel
  | smul => simp [*,smul_add]
  | letter i P ih =>
    cases i
    · rw [mul_assoc,turn_A,turn_A,ih]
      simp only [map_add,map_mul,sigma_b,mul_add,mul_one,D_leftA,zero_smul,zero_add,one_smul,
        D_sigma,mul_assoc]
      abel
    · rw [mul_assoc,turn_B,turn_B,ih,D_leftB,D_leftB,
          add_add_add_comm (a * _), CharTwo.add_self_eq_zero,zero_add,
          ← mul_add, mul_assoc, ← mul_add]

lemma IsLie.turned (h : IsLie P) : IsLie (turn P) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ i j => rw [map_add]; exact i.add j
  | smul _ _ i => rw [map_smul]; exact i.smul _
  | letter i => cases i <;> simp <;> exact .letter _
  | @ad l P h ih =>
    rw [br,map_add]
    cases l
    · rw [turn_A,turn_right_a,sigma,ih.shift_eq,mul_add,mul_smul_comm,mul_one,
        add_right_comm,← br]
      exact (ih.ad _).add (.smul _ (.letter _))
    · rw [turn_B,turn_right_b,← add_assoc,← br]
      exact (ih.ad _).add ((ih.diff _).add (ih.diff _))

/-! ## Conjugating the translation -/

/-- Both before and after decoding, translate b by 1. -/
def N : ℬ →ₗ[k] ℬ :=
  let L := LinearEquiv.ofBijective (decode (0 : k)) ⟨decode_inj _,decode_surj _⟩
  sigma.toLinearMap.comp (L.toLinearMap.comp (sigma.toLinearMap.comp L.symm.toLinearMap))

lemma N_decode (P : ℬ) :
    N (decode 0 P) = sigma (decode 0 (sigma P)) := by
  let L := LinearEquiv.ofBijective (decode (0 : k)) ⟨decode_inj _,decode_surj _⟩
  change sigma (decode 0 (sigma (L.symm (L P)))) = _
  rw [LinearEquiv.symm_apply_apply]

lemma Count.translated (h : Count r P) : Count r (N P) := by
  obtain ⟨Z,rfl⟩ := decode_surj 0 P
  have e : top r Z = Z := by
    apply decode_inj 0
    rw [← commutes_top _ (fun _ _ g => g.decoder)]
    exact h.part_eq
  have g : Count r Z := by rw [← e]; exact on_part _ _
  rw [N_decode]
  exact g.sigma_map.decoder.sigma_map

lemma N_one : N (1 : ℬ) = 1 := by simpa using N_decode (1 : ℬ)

lemma N_right_a (P) : N (P*a) = N P * a := by
  obtain ⟨Z,rfl⟩ := decode_surj 0 P
  rw [← decode_right_a,N_decode]
  simp [N_decode,decode_right_a]

lemma N_right_J (P) : N (P*J) = N P * (J+a) := by
  obtain ⟨Z,rfl⟩ := decode_surj 0 P
  rw [← decode_right_ab,N_decode]
  simp [N_decode,mul_add,decode_right_ab,decode_right_a]

lemma N_B (P) : N (b*P) = b * N P := by
  obtain ⟨Z,rfl⟩ := decode_surj 0 P
  rw [← decode_B,N_decode]
  simp [N_decode,decode_B,add_mul]

local notation "d" => D (0 : k)

lemma N_push (P) : N (d (b*P)) = a * N P + (b+1) * d (N P) := by
  obtain ⟨Z,rfl⟩ := decode_surj 0 P
  rw [← decode_A,N_decode]
  simp [N_decode,decode_A,D_sigma]

lemma d_N_d (P) : d (N (d P)) = 0 := by
  obtain ⟨Z,rfl⟩ := decode_surj 0 P
  rw [D_decode,N_decode,D_sigma,map_mul sigma,sigma_a,decode_A,D0_sq,map_zero]

lemma N_A (P) :
    N (a*P) = a * N P + (b+1)* d (N P) + b * N (d P) := by
  rw [← N_push,D_leftB,map_add,N_B,CharTwo.add_cancel_right]

lemma N_ad (P) : N (a * d P) = a * N (d P) := by
  rw [N_A,d_N_d,D0_sq]; simp

lemma d_N_A (P) : d (N (a*P)) = a * N (d P) := by
  rw [N_A,← N_push,map_add,d_N_d,D_leftB,d_N_d]
  simp

lemma N_AA (P) : N (a*(a*P)) = a * N (a*P + d P) := by
  rw [N_A,d_N_A,D_leftA,zero_smul,zero_add,N_ad,
      add_mul,one_mul,map_add,mul_add]
  rw [add_comm (b * _)]
  simp [add_assoc]

lemma N_AAA (P) :
    N (a*(a*(a*P))) = a*(a*N (a*P)) := by
  rw [N_AA,map_add,N_AA,map_add,D_leftA,zero_smul,zero_add,N_ad,← mul_add,
      CharTwo.add_cancel_right]

lemma N_AB (P) : N (a*(b*P)) = a*((b+1)*N P) := by
  rw [N_A,N_B,N_push,D_leftB]
  have comm (U) : (b+1)*(b*U) = b*((b+1)*U) := by simp [add_mul,mul_add]
  rw [add_assoc,mul_add,mul_add,add_add_add_comm,comm,
      CharTwo.add_self_eq_zero,add_zero,← add_mul,
      add_right_comm b 1 b, CharTwo.add_self_eq_zero,
      zero_add,one_mul,add_mul,one_mul,mul_add]

lemma N_AAB (P) :
    N (a*(a*(b*P))) =
    a*(a*(b*N P)) + a*((b+1)*d (N P)) := by
  rw [N_AA,map_add,N_AB,N_push,add_mul,one_mul,mul_add a (b*_),← add_assoc,
      CharTwo.add_cancel_right,mul_add]

/-- Our main translation operator. -/
def M : ℬ →ₗ[k] ℬ := turn.comp N

lemma M_def (P : ℬ) : M P = turn (N P) := rfl

lemma Count.moved (h : Count r P) : Count r (M P) := h.translated.turned

lemma M_one : M (1 : ℬ) = 1 := by rw [M_def,N_one,turn_one]

lemma M_right_a (P) : M (P*a) = M P * a := by
  rw [M_def,N_right_a,turn_right_a,M_def]

lemma M_right_J (P : ℬ) : M (P*J) = M P * J := by
  rw [M_def,N_right_J,turn_right_plusJ,M_def]

lemma M_B (P) : M (b*P) = b * M P := by
  rw [M_def,N_B,turn_B,M_def]

lemma M_AA (P) : M (a*(a*P)) = a * sigma (M (a*P + d P)) := by
  rw [M_def,N_AA,turn_A,M_def]

lemma M_AAA (P) : M (a*(a*(a*P))) = a*(a*M (a*P)) := by
  rw [M_def,N_AAA,turn_A,turn_A,map_mul sigma,sigma_a,sigma_sigma,M_def]

lemma turn_special (P) :
    turn (a*((b+1)*P)) = a*(b*sigma (turn P)) := by
  simp [add_mul]

lemma M_AB (P) : M (a*(b*P)) = a*(b*sigma (M P)) := by
  rw [M_def,N_AB,turn_special,M_def]

lemma M_AAB (P) : ∃ Q, M (a*(a*(b*P))) = a*(a*(b*M P)) + a*(b*Q) := by
  rw [M_def,N_AAB,map_add,turn_special,turn_A,turn_A,turn_B,map_mul sigma,sigma_a,sigma_sigma]
  exact ⟨_,rfl⟩

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
