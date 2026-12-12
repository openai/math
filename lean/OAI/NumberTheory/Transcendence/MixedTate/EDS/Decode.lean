module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Tracks

/-!
# Differential and decoder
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

variable (s : k)

/-- Word action of the derivation D with Da=sa, Db=a. -/
def dWord : List Bool → ℬ
  | [] => 0
  | false::w => s • (a * W k w) + a * dWord w
  | true::w => a * W k w + b * dWord w

def D : ℬ →ₗ[k] ℬ := lift (dWord s)

lemma D_word (w) : D s (W k w) = dWord s w := lift_W _ _

@[simp] lemma D_one : D s 1 = 0 := D_word s []

@[simp] lemma D_leftA (P) : D s (a * P) = s • (a * P) + a * D s P := by
  induction P using induct with
  | word => rw [← W_cons, D_word, dWord, D_word, W_cons]
  | add => simp only [mul_add, map_add, smul_add, *]; rw [add_add_add_comm]
  | _ => simp [*, smul_add, smul_comm s]

@[simp] lemma D_leftB (P) : D s (b * P) = a * P + b * D s P := by
  induction P using induct with
  | word => rw [← W_cons,D_word,dWord,D_word]
  | add => simp only [mul_add, map_add, *]; rw [add_add_add_comm]
  | _ => simp [*,smul_add]

lemma D_mul (P Q) : D s (P * Q) = D s P * Q + P * D s Q := by
  induction P using induct_left with
  | letter i =>
    cases i <;> simp [mul_assoc, *, add_mul, mul_add, add_assoc]
  | add => simp only [add_mul,map_add, *]; rw [add_add_add_comm]
  | _ => simp [*,smul_add]

@[simp] lemma D_a : D s a = s • a := by simpa using D_leftA s 1
@[simp] lemma D_b : D s b = a := by simpa using D_leftB s 1

lemma D_sigma (P) : D s (sigma P) = sigma (D s P) := by
  induction P using induct_left with
  | letter i => cases i <;> simp [*, add_mul, add_assoc]
  | _ => simp [*]

lemma Tracks.derivative (h : Tracks r P Q) :
    Tracks (r+1) (D s P) (D 0 Q) := by
  refine h.transform _ _ _ (fun w => ?_)
  induction w with
  | nil => simp only [W_nil,D_one]; exact refl On.zero
  | cons i w ih =>
    rw [W_cons]
    cases i
    · rw [ca_a,D_leftA,D_leftA,zero_smul]
      exact (((word w).leftA.smul s).up (by omega)).add ih.leftA
    · rw [ca_b,D_leftB,D_leftB]
      exact (word w).leftA.add ih.leftB

lemma Homog.cons {n} (h : Homog n P) (i) : Homog (n+1) (X k i * P) :=
  h.left _ (by simp)

lemma Homog.derivative {n} (h : Homog n P) : Homog n (D s P) := by
  refine h.image _ (fun w hw => ?_)
  subst n; clear h
  induction w with
  | nil => rw [W_nil,D_one]; exact On.zero
  | cons i w ih =>
    have hw : Homog w.length (W k w) := On.word rfl
    rw [List.length_cons,W_cons]
    cases i
    · rw [D_leftA]; exact ((hw.cons _).smul _).add (Homog.cons ih _)
    · rw [D_leftB]; exact (hw.cons _).add (Homog.cons ih _)

/-- Read compressed letters into the algebra. Outer b means multiply by
b; outer a means multiply by b then differentiate. -/
def reader : ℬ →ₐ[k] Module.End k ℬ :=
  assign ((D s).comp (LinearMap.mulLeft k b)) (LinearMap.mulLeft k b)

def decode : ℬ →ₗ[k] ℬ :=
  (LinearMap.applyₗ 1).comp (reader s).toLinearMap

lemma decode_eq (P) : decode s P = reader s P 1 := rfl

@[simp] lemma decode_one : decode s 1 = 1 := by simp [decode_eq]

lemma decode_A (P) : decode s (a * P) = D s (b * decode s P) := by
  simp only [decode_eq, map_mul, reader, assign_A]; rfl

lemma decode_B (P) : decode s (b * P) = b * decode s P := by
  simp only [decode_eq, map_mul, reader, assign_B]; rfl

lemma Tracks.decoder (h : Tracks r P Q) :
    Tracks r (decode s P) (decode 0 Q) := by
  refine h.transform _ _ 0 (fun w => ?_)
  rw [Nat.add_zero]
  induction w with
  | nil => rw [W_nil,decode_one,decode_one]; exact Tracks.one
  | cons i w ih =>
    rw [W_cons]
    cases i
    · rw [ca_a,decode_A,decode_A]; exact ih.leftB.derivative _
    · rw [ca_b,decode_B,decode_B]; exact ih.leftB

lemma Count.decoder (h : Count r P) : Count r (decode 0 P) :=
  ((Tracks.refl h).decoder 0).count

lemma Homog.decoder {n} (h : Homog n P) : Homog n (decode s P) := by
  refine h.image _ (fun w hw => ?_)
  subst n; clear h
  change Homog _ _
  induction w with
  | nil => rw [W_nil, decode_one]; exact On.one rfl
  | cons i w ih =>
    rw [List.length_cons,W_cons]
    cases i
    · rw [decode_A]; exact (ih.cons _).derivative _
    · rw [decode_B]; exact ih.cons _

lemma decode_mul (P Q) (h : D s (decode s Q) = 0) :
    decode s (P * Q) = decode s P * decode s Q := by
  induction P using induct_left with
  | letter i P ih =>
    rw [mul_assoc]
    cases i
    · rw [decode_A,ih,← mul_assoc,D_mul,h,mul_zero,add_zero,decode_A]
    · rw [decode_B,ih,decode_B,mul_assoc]
  | _ => simp [*,add_mul]

lemma decode_split (P) : decode s P =
    P [] • 1 + a * decode s (res false P) +
      b * (D s (decode s (res false P)) + decode s (res true P)) := by
  conv => lhs; rw [← split_first P]
  rw [map_add,map_add,map_smul,decode_one,decode_A,D_leftB,decode_B,mul_add]
  simp only [add_assoc]

lemma decode_inj : Function.Injective (decode s) := by
  rw [injective_iff_map_eq_zero]
  intro P h
  induction P using residual_induction with
  | zero => rfl
  | step P ih =>
    rw [decode_split] at h
    have he : P [] = 0 := by simpa using congrArg (coeff []) h
    have hx : decode s (res false P) = 0 := by simpa using congrArg (res false) h
    have hy : decode s (res true P) = 0 := by simpa [hx] using congrArg (res true) h
    rw [← split_first P]; simp [he,ih _ hx,ih _ hy]

variable [CharP k 2]

lemma D_sq (P) : D s (D s P) = s • D s P := by
  induction P using induct_left with
  | letter i =>
    cases i <;> simp [*,smul_add,add_assoc]
  | _ => simp [*,smul_add,smul_comm s]

@[simp] lemma D0_sq (P : ℬ) : D 0 (D 0 P) = 0 := by rw [D_sq, zero_smul]

lemma D_decode (P) : D s (decode s P) =
    decode s (a * (s • res false P + res true P)) := by
  conv => lhs; rw [← split_first P]
  rw [map_add,map_add (decode s),map_smul,decode_one,decode_A,decode_B,
      map_add,map_add,map_smul,D_one,smul_zero,zero_add,D_sq,
      mul_add,map_add,mul_smul_comm,map_smul,decode_A,decode_A]

lemma decode_surj : Function.Surjective (decode s) := by
  intro P
  induction P using induct_left with
  | one => exact ⟨1,decode_one s⟩
  | letter i P ih =>
    obtain ⟨V,rfl⟩ := ih
    cases i
    · refine ⟨a * V - b * (a * (s • res false V + res true V)), ?_⟩
      rw [map_sub,decode_B,← D_decode,decode_A,D_leftB,add_sub_cancel_right]
    · exact ⟨_,decode_B ..⟩
  | add _ _ i j =>
    obtain ⟨_,rfl⟩ := i
    obtain ⟨_,rfl⟩ := j
    exact ⟨_,map_add ..⟩
  | smul _ _ i =>
    obtain ⟨_,rfl⟩ := i
    exact ⟨_,map_smul ..⟩

/-! ## Dictionary entries -/

/-- Basic bracket. -/
def J : ℬ := ⁅a,b⁆

lemma J_eq : J = a*b + b*a := br _ _

omit [CharP k 2] in
@[simp] lemma D0_a : D 0 a = 0 := by simp

@[simp] lemma D0_J : D 0 (J : ℬ) = 0 := by
  rw [J_eq]
  simp

@[simp] lemma sigma_J : sigma (J : ℬ) = J := by
  rw [J_eq,map_add,map_mul,map_mul,sigma_a,sigma_b,mul_add,add_mul,mul_one,one_mul,
    add_add_add_comm]
  simp

omit [CharP k 2] in
@[simp] lemma decode0_a : decode 0 a = a := by simpa using decode_A (0 : k) 1

@[simp] lemma decode0_ab : decode 0 (a*b) = J := by
  have h : decode 0 b = b := by simpa using decode_B (0 : k) 1
  simp [decode_A,h,J_eq]

omit [CharP k 2] in
lemma decode_right_a (P) : decode 0 (P * a) = decode 0 P * a := by
  rw [decode_mul,decode0_a]; simp

lemma decode_right_ab (P) : decode 0 (P * (a*b)) = decode 0 P * J := by
  rw [decode_mul,decode0_ab]; simp

lemma decoded_code (P : ℬ) :
    decode 0 (assign (a*b) a P) = assign J a P := by
  induction P using induct with
  | word w =>
    induction w using List.reverseRecOn with
    | nil => simp [W_nil]
    | append_singleton w i ih =>
      rw [W_append,← X]; simp only [map_mul]
      cases i <;> simp only [assign_A,assign_B,decode_right_ab,decode_right_a,ih]
  | _ => simp [*]

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
