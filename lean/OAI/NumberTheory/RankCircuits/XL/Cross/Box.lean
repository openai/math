module

public import OAI.NumberTheory.RankCircuits.XL.Auto.QGroup

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto

abbrev Mat := Matrix (Fin 2) (Fin 2)

section

variable (R : Type*) [CommRing R]

def ink : Mat ℤ →+* Mat R :=
  (Int.castRingHom R).mapMatrix

theorem ink_injective [CharZero R] : Function.Injective (ink R) :=
  Matrix.map_injective (Int.cast_injective (α := R))

variable (M : Mat ℤ)

@[simp] theorem ink_apply (i j : Fin 2) : ink R M i j = M i j := rfl

@[simp] theorem det_ink : (ink R M).det = M.det :=
  ((Int.castRingHom R).map_det M).symm

@[simp] theorem map_ink {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (ink R M).map f = ink S M := by ext; simp

def stamp (h : IsUnit (M.det : R)) : GL2 R :=
  ⟨M 0 0, M 0 1, M 1 0, M 1 1, by simpa [Matrix.det_fin_two] using h⟩

@[simp] theorem mat_stamp (h) : (stamp R M h).mat = ink R M := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem val_det_stamp (h) : ((stamp R M h).det : R) = M.det := by
  rw [← GL2.det_mat, mat_stamp, det_ink]

end

@[ext] structure Box where
  mat : Mat ℤ
  pos : 0 < mat.det

namespace Box

variable (A B : Box)

instance : One Box := ⟨⟨1, by simp⟩⟩

def mul : Box :=
  ⟨A.mat * B.mat, by rw [Matrix.det_mul]; exact mul_pos A.pos B.pos⟩

instance : Mul Box := ⟨curtain mul⟩

@[simp] theorem mat_one : (1 : Box).mat = 1 := rfl

@[simp] theorem mat_mul : (A * B).mat = A.mat * B.mat := by
  change (curtain mul A B).mat = _
  rw [curtain_eq]
  rfl

instance : Monoid Box where
  one_mul a := Box.ext (by simp)
  mul_one a := Box.ext (by simp)
  mul_assoc a b c := Box.ext (by simp [mul_assoc])

def det : Box →* ℕ where
  toFun A := A.mat.det.toNat
  map_one' := by simp
  map_mul' a b := by rw [mat_mul, Matrix.det_mul, Int.toNat_mul a.pos.le b.pos.le]

@[simp] theorem det_mat : A.mat.det = A.det :=
  (Int.toNat_of_nonneg A.pos.le).symm

theorem det_pos : 0 < A.det := by
  have h := A.pos
  rw [det_mat] at h
  exact_mod_cast h

theorem det_ne : A.det ≠ 0 := A.det_pos.ne'

def qval : QG :=
  ⟨stamp ℚ A.mat (isUnit_iff_ne_zero.mpr (by exact_mod_cast A.pos.ne')),
   by rw [val_det_stamp]; exact_mod_cast A.pos⟩

def q : Box →* QG where
  toFun := qval
  map_one' := QG.ext (GL2.mat_injective (by simp [qval]))
  map_mul' _ _ := QG.ext (GL2.mat_injective (by simp [qval]))

@[simp] theorem mat_q : A.q.m.mat = ink ℚ A.mat := by simp [q, qval]

@[simp] theorem qa : A.q.m.a = A.mat 0 0 := rfl
@[simp] theorem qb : A.q.m.b = A.mat 0 1 := rfl
@[simp] theorem qc : A.q.m.c = A.mat 1 0 := rfl
@[simp] theorem qd : A.q.m.d = A.mat 1 1 := rfl

theorem q_injective : Function.Injective q := by
  intro A B h
  apply Box.ext
  apply ink_injective ℚ
  rw [← mat_q, ← mat_q, h]

instance : IsCancelMul Box :=
  q_injective.isCancelMul q (map_mul q)

def sd : SG →* Box where
  toFun γ := ⟨γ, by simp⟩
  map_one' := rfl
  map_mul' _ _ := Box.ext (by rw [mat_mul]; rfl)

@[simp] theorem mat_sd (γ : SG) : (sd γ).mat = γ := rfl

@[simp] theorem q_sd (γ : SG) : (sd γ).q = sgQ γ := rfl

theorem sd_injective : Function.Injective sd :=
  fun _ _ h => sgQ_injective (congrArg q h)

@[simp] theorem det_sd (γ : SG) : (sd γ).det = 1 := by
  have h : ((sd γ).det : ℤ) = 1 := by rw [← det_mat, mat_sd]; simp
  exact_mod_cast h

theorem exists_sd (h : A.det = 1) : ∃ γ, sd γ = A :=
  ⟨⟨A.mat, by simp [h]⟩, rfl⟩

def scale (n : ℕ) (h : n ≠ 0) : Box :=
  ⟨n • (1 : Mat ℤ), by
    rw [Matrix.det_smul_of_tower]
    simp
    positivity⟩

@[simp] theorem mat_scale (n : ℕ) (h) : (scale n h).mat = n • 1 := rfl

@[simp] theorem det_scale (n : ℕ) (h) : (scale n h).det = n ^ 2 := by
  apply Int.ofNat_inj.mp
  rw [← det_mat, mat_scale, Matrix.det_smul_of_tower, Matrix.det_one]
  simp

theorem q_scale (n : ℕ) (h) :
    (scale n h).q = QG.scalar (Units.mk0 (n : ℚ) (by exact_mod_cast h)) := by
  ext <;> simp [Matrix.smul_apply]

def adj : Box :=
  ⟨A.mat.adjugate, by rw [Matrix.det_adjugate]; exact pow_pos A.pos _⟩

@[simp] theorem mat_adj : A.adj.mat = A.mat.adjugate := rfl

@[simp] theorem det_adj : A.adj.det = A.det := by
  apply Int.ofNat_inj.mp
  rw [← det_mat, mat_adj, Matrix.det_adjugate]
  simp

theorem mul_adj : A * A.adj = scale A.det A.det_ne := by
  apply Box.ext
  rw [mat_mul, mat_adj, Matrix.mul_adjugate, mat_scale, det_mat, natCast_zsmul]

theorem adj_mul : A.adj * A = scale A.det A.det_ne := by
  apply Box.ext
  rw [mat_mul, mat_adj, Matrix.adjugate_mul, mat_scale, det_mat, natCast_zsmul]

end Box

end OAI.NumberTheory.RankCircuits.XL.Cross
