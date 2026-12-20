module
public import OAI.NumberTheory.RankCircuits.ScaleSeq

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA ScaleSeq Growth

def chipN (i : ℕ) : ℕˢ :=
  if i ≤ 10000 then QN i else QN 10000 ^ ((Qbits 10000) ^ i)
def chip (i : ℕ) : ℝˢ := chipN i

@[trop_trigger hnatCast]
theorem chipCast (i) : (chipN i : ℝˢ) = chip i := rfl

private def extC (i : ℕ) := (Qbits 10000 : ℝˢ) ^ i

private theorem ext_est (i) :
    1 ≤ extC i ∧ extC i ≼ₐ[hlog (Q 10000)] 1 := by
  have : extC i ≼ₐ[(Qbits 10000 : ℝˢ)] 1 := by
    refine ⟨i, ?_⟩
    rw [extC,abs_pow,abs_one,mul_one,max_eq_right (by trop)]
  exact ⟨one_le_pow₀ (by trop),by trop⟩

private theorem chip_eq {i} (h : i ≤ 10000) : chip i = Q i := by
  rw [chip,chipN,ite_eq_left h]; rfl

private theorem chip_exp {i} (h : 10000 < i) :
    chip i = hexp (extC i * hlog (Q 10000)) := by
  rw [chip,chipN,ite_eq_right (by omega),
      show extC i = ((Qbits 10000 ^ i : ℕˢ):ℝˢ) by rw [extC]; norm_cast]
  have p := Q_pos 10000
  unfold Q at *
  standardize with p
  rw [Real.exp_nat_mul,Real.exp_log p]
  norm_cast

@[trop_trigger chip]
theorem chip_bounds (i) :
    Q (min i 10000) ≤ chip i ∧ chip i ≤ Q i ∧ chip i ≤ Q 10001 := by
  rcases le_or_gt i 10000 with h|h
  · rw [chip_eq h,min_eq_left h]
    exact ⟨le_rfl,le_rfl,Q_strictMono.monotone (by omega)⟩
  have lo : hlog (Q 10000) ≤ extC i * hlog (Q 10000) := le_mul_of_one_le_left (by trop) (ext_est i).1
  have hi : extC i * hlog (Q 10000) ≤ hlog (Q 10001) := by trop [ext_est i]
  have p := Q_pos 10000
  have q := Q_pos 10001
  rw [min_eq_right h.le,chip_exp h]
  constructor
  · standardize with p lo; exact (Real.log_le_iff_le_exp p).mp lo
  suffices hexp (extC i * hlog (Q 10000)) ≤ Q 10001 from
    ⟨this.trans (Q_strictMono.monotone h), this⟩
  standardize with q hi
  exact (Real.le_log_iff_exp_le q).mp hi

@[trop_nat_chain chip]
theorem chip_gap {i j} (h : i < j) : 1 ≺ₐ[chip i] chip j := by
  rcases le_or_gt j 10000 with e|e
  · rw [chip_eq (h.le.trans e),chip_eq e]; exact Q_gap h
  have x : 0 < extC j * hlog (Q 10000) := by trop [ext_est j]
  rcases le_or_gt i 10000 with l|l
  · have a : (Qbits 10000 : ℝˢ) ≤ extC j :=
      le_self_pow₀ (by trop) (by omega)
    have b : 1 ≺ₐ[Q 10000] chip j := by
      rw [← Q_exp,chip_exp e]
      refine hexp_gap _ _ (by rw [Q_exp]; trop) x ?_
      rw [← hlog_Q]
      trop
    trop [Q_strictMono.monotone l]
  rw [chip_exp e,chip_exp l]
  refine hexp_gap _ _ (by rw [← chip_exp l]; trop) x ?_
  have : extC i * (Qbits 10000 : ℝˢ) ≤ extC j := by
    unfold extC; rw [← pow_succ]
    exact pow_le_pow_right₀ (by trop) h
  trop [ext_est i]

theorem chipN_pos (i) : 0 < chipN i := by
  exact_mod_cast (show 0 < (chipN i : ℝˢ) by trop)

example : 1 ≺ₐ[chip 100] Q 101 := by trop
example : 1 ≺ₐ[Q 100] chip 101 := by trop

end OAI.NumberTheory.RankCircuits.Dynamo
