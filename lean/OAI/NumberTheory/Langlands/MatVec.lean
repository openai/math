module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat.MatCoord
public import OAI.NumberTheory.Langlands.AbelConcrete

/-!
# Model coordinates on arrays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections.Packet
open Mat
open scoped Ac

variable (M : ModelA Mat) {a b : Mat}

private def sumAux (x : M.El a) : Mor a b →+ M.El b :=
  AddMonoidHom.mk' (fun f => M.act f x) (fun f g => M.act_add f g x)

private theorem zeroAux (x : M.El a) : M.act (0 : Mor a b) x = 0 :=
  (sumAux (b := b) M x).map_zero

namespace ModelA

/-- Array elements in coordinates. -/
def matVec : M.El a ≃+ (Idx a → M.El Mat.one) where
  toFun x i := M.act (pr i) x
  invFun v := ∑ i, M.act (iota i) (v i)
  left_inv x := by
    have := map_sum (sumAux M x) (fun i : Idx a => pr i ≫ₐ iota i) Finset.univ
    change _ = ∑ i : Idx a, M.act (pr i ≫ₐ iota i) x at this
    rw [sum_pr_iota] at this
    change M.act (aid a) x = _ at this
    simpa only [act_seq, act_aid] using this.symm
  right_inv v := by
    funext j
    change M.act (pr j) (∑ i, M.act (iota i) (v i)) = v j
    rw [map_sum]
    simp only [← act_seq, iota_pr]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, act_aid]
    · intro i _ h
      rw [ite_eq_right h, zeroAux]
    · simp
  map_add' x y := funext fun i => map_add (M.act (pr i)) x y

theorem matVec_apply (x : M.El a) (i) : M.matVec x i = M.act (pr i) x := rfl

theorem matVec_symm_apply (v : Idx a → M.El Mat.one) :
    M.matVec.symm v = ∑ i, M.act (iota i) (v i) := rfl

@[simp] theorem matVec_one (x : M.El Mat.one) (i) : M.matVec x i = x := by
  have h : pr i = aid Mat.one := Mat.ext fun j k => by
    rw [show i = j from Subsingleton.elim .., get_pr, get_aid]
  rw [matVec_apply, h, act_aid]

@[simp] theorem matVec_pull (f : Idx b → Idx a) (x : M.El a) (i) :
    M.matVec (M.act (pull f) x) i = M.matVec x (f i) := by
  rw [matVec_apply, ← act_seq, pull_pr]; rfl

@[simp] theorem matVec_row (x : M.El (Mat.prod a b)) (i j) :
    M.matVec (M.act (row i) x) j = M.matVec x (pair i j) :=
  M.matVec_pull (pair i) x j

@[simp] theorem matVec_col (x : M.El (Mat.prod a b)) (i j) :
    M.matVec (M.act (col j) x) i = M.matVec x (pair i j) :=
  M.matVec_pull (pair · j) x i

@[simp] theorem matVec_fst (x : M.El (bip a b)) (i) :
    M.matVec (M.act bip.fst x) i = M.matVec x (left i) := by
  rw [fst_eq_pull, matVec_pull]

@[simp] theorem matVec_snd (x : M.El (bip a b)) (j) :
    M.matVec (M.act bip.snd x) j = M.matVec x (right j) := by
  rw [snd_eq_pull, matVec_pull]

end ModelA

namespace ArithmeticIntersections.Packet.Mat

/-- Scalar matrix. -/
def scalar (a : Mat) (q : ℚ) : Mor a a := of fun i j => if i = j then q else 0

@[simp] theorem get_scalar (q : ℚ) (i j) : get (scalar a q) i j = if i = j then q else 0 := rfl
@[simp] theorem scalar_zero : scalar a 0 = 0 := Mat.ext (by simp)
@[simp] theorem scalar_one : scalar a 1 = aid a := Mat.ext (by simp)

theorem scalar_add (q r : ℚ) : scalar a (q + r) = scalar a q + scalar a r := by
  apply Mat.ext; intro i j
  simp only [get_add, get_scalar]; split <;> simp

@[simp] theorem get_seq_scalar (f : Mor a b) (q : ℚ) (i j) :
    get (f ≫ₐ scalar b q) i j = q * get f i j := by simp [get_seq]

@[simp] theorem get_scalar_seq (f : Mor a b) (q : ℚ) (i j) :
    get (scalar a q ≫ₐ f) i j = get f i j * q := by simp [get_seq]

theorem scalar_naturality (f : Mor a b) (q : ℚ) :
    scalar a q ≫ₐ f = f ≫ₐ scalar b q :=
  Mat.ext (by simp [mul_comm])

theorem scalar_mul (q r : ℚ) :
    scalar a (q * r) = scalar a r ≫ₐ scalar a q := by
  apply Mat.ext; intro i j
  rw [get_seq_scalar, get_scalar, get_scalar]; split <;> simp

theorem entry (f : Mor a b) (i j) :
    iota j ≫ₐ f ≫ₐ pr i = scalar one (get f i j) := by
  apply Mat.ext; intro k l
  rw [iota, get_push_seq, pr, get_seq_pull, get_scalar, ite_eq_left (Subsingleton.elim ..)]

end ArithmeticIntersections.Packet.Mat

namespace ArithmeticIntersections.Packet

scoped instance : Module ℚ (M.El a) where
  smul q x := M.act (scalar a q) x
  smul_zero q := map_zero (M.act (scalar a q))
  smul_add q := map_add (M.act (scalar a q))
  one_smul x := by
    change M.act (scalar a 1) x = x
    rw [scalar_one, M.act_aid]
  mul_smul q r x := by
    change M.act (scalar a (q * r)) x = M.act (scalar a q) (M.act (scalar a r) x)
    rw [scalar_mul, M.act_seq]
  add_smul q r x := by
    change M.act (scalar a (q + r)) x = M.act (scalar a q) x + M.act (scalar a r) x
    rw [scalar_add, M.act_add]
  zero_smul x := by
    change M.act (scalar a 0) x = 0
    rw [scalar_zero, zeroAux]

end ArithmeticIntersections.Packet

namespace ModelA

@[simp] theorem act_scalar (q : ℚ) (x : M.El a) :
    M.act (scalar a q) x = q • x := rfl

theorem matVec_act (f : Mor a b) (x : M.El a) (i) :
    M.matVec (M.act f x) i = ∑ j, get f i j • M.matVec x j := by
  obtain ⟨v, rfl⟩ := M.matVec.symm.surjective x
  rw [AddEquiv.apply_symm_apply, matVec_apply, ← act_seq, matVec_symm_apply, map_sum]
  simp only [← act_seq, entry, act_scalar]

theorem matVec_push (f : Idx a → Idx b) (x : M.El a) (i) :
    M.matVec (M.act (push f) x) i = ∑ j, if i = f j then M.matVec x j else 0 := by
  simp [matVec_act]

end ModelA
end OAI.NumberTheory.Langlands
