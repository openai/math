module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Exact matrix actions on complex digit labels

Act on columns, on the left. For the wire map given by M,
reduce to our band `b` bits; the induced label map is therefore
`act Mᵀ` after reduction (pullback).
For invertible M this gives a forward label permutation via
inverse transpose, called `dual`.

Use `iAct b`, `pAct b` over ℤ and ℤ_[2], similarly
`iDual b`, `pDual b`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ComplexDigits

open Matrix Groups

variable {b : ℕ} {ι κ ρ : Type}

section

variable [Fintype κ]

/-- Act on label columns. -/
def act (M : Matrix ι κ (Bits b)) : ComplexDigits b κ →+ ComplexDigits b ι where
  toFun x i := (M.mulVec (fun k => (x k).1) i, M.mulVec (fun k => (x k).2) i)
  map_zero' := by ext <;> exact congrFun (mulVec_zero M) _
  map_add' _ _ := by ext <;> exact congrFun (mulVec_add M _ _) _

lemma act_fst (M : Matrix ι κ (Bits b)) (x : ComplexDigits b κ) (i : ι) :
    (act M x i).1 = (M *ᵥ (fun k => (x k).1)) i := rfl

lemma act_snd (M : Matrix ι κ (Bits b)) (x : ComplexDigits b κ) (i : ι) :
    (act M x i).2 = (M *ᵥ (fun k => (x k).2)) i := rfl

lemma act_apply (M : Matrix ι κ (Bits b)) (x : ComplexDigits b κ) (i : ι) :
    act M x i = ∑ k, M i k • x k := by
  ext
  · rw [act_fst, Prod.fst_sum]; rfl
  · rw [act_snd, Prod.snd_sum]; rfl

lemma act_mul [Fintype ρ] (M : Matrix ι κ (Bits b)) (N : Matrix κ ρ (Bits b)) (x : ComplexDigits b ρ) :
    act (M*N) x = act M (act N x) := by
  ext <;> simp [act_fst, act_snd, mulVec_mulVec]

lemma act_add (M N : Matrix ι κ (Bits b)) (x : ComplexDigits b κ) :
    act (M + N) x = act M x + act N x := by
  ext <;> simp [act_fst, act_snd, add_mulVec]

lemma act_neg (M : Matrix ι κ (Bits b)) (x : ComplexDigits b κ) :
    act (-M) x = -act M x := by
  ext <;> simp [act_fst, act_snd, neg_mulVec]

lemma act_zero (x : ComplexDigits b κ) : act (0 : Matrix ι κ _) x = 0 := by
  ext <;> simp [act_fst, act_snd]

variable [DecidableEq κ]

lemma act_one (x : ComplexDigits b κ) : act (1 : Matrix κ κ _) x = x := by
  ext <;> simp [act_fst, act_snd]

def perm : GL κ (Bits b) →* Equiv.Perm (ComplexDigits b κ) where
  toFun M :=
    { toFun := act M.val
      invFun := act M⁻¹.val
      left_inv x := by simp [← act_mul, act_one]
      right_inv x := by simp [← act_mul, act_one] }
  map_one' := Equiv.ext act_one
  map_mul' M N := Equiv.ext (act_mul M.val N.val)

def dual : GL κ (Bits b) →* Equiv.Perm (ComplexDigits b κ) :=
  perm.comp glDual

lemma perm_apply (M : GL κ (Bits b)) (x : ComplexDigits b κ) :
    perm M x = act M.val x := rfl

lemma dual_apply (M : GL κ (Bits b)) (x : ComplexDigits b κ) :
    dual M x = act M⁻¹.valᵀ x := rfl

lemma dual_inv_apply (M : GL κ (Bits b)) (x : ComplexDigits b κ) :
    (dual M)⁻¹ x = act M.valᵀ x := rfl

end

section

variable (b) [Fintype κ]

def iAct (M : Matrix ι κ ℤ) : ComplexDigits b κ →+ ComplexDigits b ι :=
  act (M.map (Int.castRingHom _))

variable {b}

lemma iAct_mul [Fintype ρ] (M : Matrix ι κ ℤ) (N : Matrix κ ρ ℤ) (x : ComplexDigits b ρ) :
    iAct b (M*N) x = iAct b M (iAct b N x) := by
  unfold iAct
  rw [Matrix.map_mul, act_mul]

lemma iAct_add (M N : Matrix ι κ ℤ) (x : ComplexDigits b κ) :
    iAct b (M + N) x = iAct b M x + iAct b N x := by
  unfold iAct
  rw [Matrix.map_add, act_add]
  simp

lemma iAct_neg (M : Matrix ι κ ℤ) (x : ComplexDigits b κ) :
    iAct b (-M) x = -iAct b M x := by
  unfold iAct
  rw [Matrix.map_neg, act_neg]
  simp

lemma iAct_zero (x : ComplexDigits b κ) : iAct b (0 : Matrix ι κ _) x = 0 := by
  unfold iAct
  rw [Matrix.map_zero, act_zero]
  simp

variable [DecidableEq κ]

lemma iAct_one (x : ComplexDigits b κ) : iAct b (1 : Matrix κ κ _) x = x := by
  unfold iAct
  rw [Matrix.map_one, act_one] <;> simp

variable (b)

def iPerm : GL κ ℤ →* Equiv.Perm (ComplexDigits b κ) :=
  perm.comp (GeneralLinearGroup.map (Int.castRingHom _))

def iDual : GL κ ℤ →* Equiv.Perm (ComplexDigits b κ) :=
  dual.comp (GeneralLinearGroup.map (Int.castRingHom _))

variable {b}

lemma iPerm_apply (M : GL κ ℤ) (x : ComplexDigits b κ) :
    iPerm b M x = iAct b M.val x := rfl

lemma iDual_apply (M : GL κ ℤ) (x : ComplexDigits b κ) :
    iDual b M x = iAct b M⁻¹.valᵀ x := rfl

lemma iDual_inv_apply (M : GL κ ℤ) (x : ComplexDigits b κ) :
    (iDual b M)⁻¹ x = iAct b M.valᵀ x := rfl

end

section

variable (b) [Fintype κ]

def pAct (M : Matrix ι κ ℤ_[2]) : ComplexDigits b κ →+ ComplexDigits b ι :=
  act (M.map (PadicInt.toZModPow b))

variable {b}

lemma pAct_mul [Fintype ρ] (M : Matrix ι κ ℤ_[2]) (N : Matrix κ ρ ℤ_[2]) (x : ComplexDigits b ρ) :
    pAct b (M*N) x = pAct b M (pAct b N x) := by
  unfold pAct
  rw [Matrix.map_mul, act_mul]

lemma pAct_add (M N : Matrix ι κ ℤ_[2]) (x : ComplexDigits b κ) :
    pAct b (M + N) x = pAct b M x + pAct b N x := by
  unfold pAct
  rw [Matrix.map_add, act_add]
  simp

lemma pAct_neg (M : Matrix ι κ ℤ_[2]) (x : ComplexDigits b κ) :
    pAct b (-M) x = -pAct b M x := by
  unfold pAct
  rw [Matrix.map_neg, act_neg]
  simp

lemma pAct_zero (x : ComplexDigits b κ) : pAct b (0 : Matrix ι κ _) x = 0 := by
  unfold pAct
  rw [Matrix.map_zero, act_zero]
  simp

variable [DecidableEq κ]

lemma pAct_one (x : ComplexDigits b κ) : pAct b (1 : Matrix κ κ _) x = x := by
  unfold pAct
  rw [Matrix.map_one, act_one] <;> simp

variable (b)

def pPerm : GL κ ℤ_[2] →* Equiv.Perm (ComplexDigits b κ) :=
  perm.comp (GeneralLinearGroup.map (PadicInt.toZModPow b))

def pDual : GL κ ℤ_[2] →* Equiv.Perm (ComplexDigits b κ) :=
  dual.comp (GeneralLinearGroup.map (PadicInt.toZModPow b))

variable {b}

lemma pPerm_apply (M : GL κ ℤ_[2]) (x : ComplexDigits b κ) :
    pPerm b M x = pAct b M.val x := rfl

lemma pDual_apply (M : GL κ ℤ_[2]) (x : ComplexDigits b κ) :
    pDual b M x = pAct b M⁻¹.valᵀ x := rfl

lemma pDual_inv_apply (M : GL κ ℤ_[2]) (x : ComplexDigits b κ) :
    (pDual b M)⁻¹ x = pAct b M.valᵀ x := rfl

end

lemma iAct_apply [Fintype κ] (M : Matrix ι κ ℤ) (x : ComplexDigits b κ) (i : ι) :
    iAct b M x i = ∑ k, M i k • x k := by
  rw [iAct, act_apply]
  simp only [map_apply, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]

lemma pAct_apply [Fintype κ] (M : Matrix ι κ ℤ_[2]) (x : ComplexDigits b κ) (i : ι) :
    pAct b M x i = ∑ k, PadicInt.toZModPow b (M i k) • x k :=
  act_apply _ x i

section

variable (b) [Fintype κ]

lemma pAct_cast (M : Matrix ι κ ℤ) :
    pAct b (M.map (Int.castRingHom _)) = iAct b M := by
  unfold pAct iAct
  congr 1
  ext
  simp

lemma pAct_cast' (M : Matrix ι κ ℤ) :
    pAct b (M.map Int.cast) = iAct b M :=
  pAct_cast b M

variable [DecidableEq κ]

lemma pPerm_cast (M : GL κ ℤ) :
    pPerm b (GeneralLinearGroup.map (Int.castRingHom _) M) = iPerm b M :=
  Equiv.ext fun x => DFunLike.congr_fun (pAct_cast b M.val) x

lemma pDual_cast (M : GL κ ℤ) :
    pDual b (GeneralLinearGroup.map (Int.castRingHom _) M) = iDual b M :=
  pPerm_cast b (glDual M)

end

end OAI.NumberTheory.Transcendence.Schanuel.ComplexDigits
