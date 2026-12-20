module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Box
public import OAI.NumberTheory.RankCircuits.XL.Auto.Back

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

def Ends (C B : Box) : Prop := ∃ A, C = A * B

theorem ends_adj (C B : Box) :
    Ends C B ↔ Ends (C * B.adj) (Box.scale B.det B.det_ne) := by
  simp only [Ends, ← B.mul_adj, ← mul_assoc, mul_left_inj]

private theorem pos_quotient (C : Box) (n : ℕ) (M : Mat ℤ) (e : C.mat = n • M) :
    0 < M.det := by
  have h := C.pos
  rw [e, Matrix.det_smul_of_tower, nsmul_eq_mul] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem ends_scale (C : Box) (n : ℕ) (h : n ≠ 0) :
    Ends C (Box.scale n h) ↔ ink (ZMod n) C.mat = 0 := by
  constructor
  · rintro ⟨A,rfl⟩
    rw [Box.mat_mul, Box.mat_scale, mul_smul_comm, map_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
  · intro h0
    have d (i j) : (n : ℤ) ∣ C.mat i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Matrix.ext_iff.mpr h0 i j)
    choose f hf using d
    have e : C.mat = n • Matrix.of f := by ext i j; simpa using hf i j
    refine ⟨⟨_, pos_quotient C n _ e⟩, Box.ext ?_⟩
    rw [Box.mat_mul, Box.mat_scale, mul_smul_comm, mul_one]
    exact e

theorem ends_iff (C B : Box) :
    Ends C B ↔ ink (ZMod B.det) C.mat * ink (ZMod B.det) B.adj.mat = 0 := by
  rw [ends_adj, ends_scale, Box.mat_mul, map_mul]

variable (q : Primes)

abbrev BranchIndex := Option (Fin q.val)

def branch : BranchIndex q → Box
  | none => ⟨!![q.val,0;0,1], by simpa [Matrix.det_fin_two_of] using q.property.pos⟩
  | some i => ⟨!![1,-(i.val : ℤ);0,q.val], by simpa [Matrix.det_fin_two_of] using q.property.pos⟩

@[simp] theorem det_branch (i : BranchIndex q) : (branch q i).det = q.val := by
  apply Int.ofNat_inj.mp
  rw [← Box.det_mat]
  cases i <;> simp [branch, Matrix.det_fin_two_of]

theorem q_branch (i : BranchIndex q) : (branch q i).q = Hecke.back q i := by
  cases i <;> ext <;> simp [branch]

def roundBox : Box := Box.scale q.val q.property.ne_zero

@[simp] theorem det_roundBox : (roundBox q).det = q.val ^ 2 := Box.det_scale ..

theorem ends_round {C : Box} (h : Ends C (roundBox q)) (i : BranchIndex q) :
    Ends C (branch q i) := by
  rw [roundBox, ends_scale] at h
  rw [ends_iff, det_branch, h, zero_mul]

private theorem ends_none (C : Box) :
    Ends C (branch q none) ↔ (ink (ZMod q.val) C.mat).col 0 = 0 := by
  rw [ends_iff, det_branch, ← Matrix.ext_iff, funext_iff]
  simp [branch, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.forall_fin_two]

private theorem ends_some (C : Box) (i : Fin q.val) :
    Ends C (branch q (some i)) ↔
      (i.val : ZMod q.val) • (ink (ZMod q.val) C.mat).col 0 +
        (ink (ZMod q.val) C.mat).col 1 = 0 := by
  rw [ends_iff, det_branch, ← Matrix.ext_iff, funext_iff]
  simp [branch, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.forall_fin_two]
  simp only [mul_comm]

private theorem unique_slope {K : Type*} [Field K] (M : Mat K) (d : M.det = 0) (nz : M.col 0 ≠ 0) :
    ∃! t : K, t • M.col 0 + M.col 1 = 0 := by
  obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
  have h : v 0 • M.col 0 + v 1 • M.col 1 = 0 := by
    funext i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun e i
  have ne : v 1 ≠ 0 := by
    intro h1
    rw [h1, zero_smul, add_zero] at h
    have h0 := (smul_eq_zero.mp h).resolve_right nz
    exact hv (funext (Fin.forall_fin_two.mpr ⟨h0,h1⟩))
  let t := (v 1)⁻¹ * v 0
  have a : t • M.col 0 + M.col 1 = 0 := by
    simpa [t, smul_add, mul_smul, ne] using congrArg ((v 1)⁻¹ • ·) h
  refine ⟨t,a,?_⟩
  intro t' b
  have eq : (t' - t) • M.col 0 = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_right_cancel (b.trans a.symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right nz)

theorem unique_end {C : Box} (d : q.val ∣ C.det) (h : ¬ Ends C (roundBox q)) :
    ∃! i, Ends C (branch q i) := by
  let M := ink (ZMod q.val) C.mat
  have hd : M.det = 0 := by simpa [M, ZMod.natCast_eq_zero_iff] using d
  rcases eq_or_ne (M.col 0) 0 with z|nz
  · rw [roundBox, ends_scale] at h
    have nz : M.col 1 ≠ 0 := by
      intro e
      exact h (Matrix.ext (fun i => Fin.forall_fin_two.mpr ⟨congrFun z i, congrFun e i⟩))
    refine ⟨none, (ends_none ..).mpr z, ?_⟩
    rintro (_|i) u
    · rfl
    · rw [ends_some, z, smul_zero, zero_add] at u
      exact (nz u).elim
  obtain ⟨t,ht,un⟩ := unique_slope M hd nz
  let j : Fin q.val := ⟨t.val,t.val_lt⟩
  have e : (j.val : ZMod q.val) = t := ZMod.natCast_zmod_val t
  refine ⟨some j, (ends_some ..).mpr (by rw [e]; exact ht), ?_⟩
  rintro (_|i) u
  · exact (nz ((ends_none ..).mp u)).elim
  · exact congrArg some (Hecke.fin_injective q ((un _ ((ends_some ..).mp u)).trans e.symm))

end OAI.NumberTheory.RankCircuits.XL.Cross
