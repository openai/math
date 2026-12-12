module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyBoundary

import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Matrix
import OAI.NumberTheory.Transcendence.Groups.RSys.Stable

/-!
# Logarithm of quasi-unipotent monodromy

On every unipotent power cover, the nilpotent logarithm scales by the
degree. It respects rationality, invariant subspaces, and intertwining.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open Matrix Groups NormedSpace
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {T N : Matrix n n ℂ} {T' : Matrix m m ℂ} {d e : ℕ}

/-! ## nilpotent/unipotent conversion -/

private lemma exp_eq_nil (h : IsNilpotent N) :
    exp N = (nilExp N).val :=
  (Grid.exp_of_pow_zero ℚ (isNilpotent_iff_pow_card.mp h)).trans (nilExp_val_sum h).symm

private lemma unit_aux (h : IsNilpotent (T-1)) : IsUnit T := by
  simpa only [add_sub_cancel] using h.isUnit_one_add

lemma exp_unip (h : IsNilpotent N) : IsNilpotent (exp N - 1) := by
  rw [exp_eq_nil h]
  exact isUnip_nilExp _

lemma isNilpotent_unipotentLog (h : IsNilpotent (T-1)) : IsNilpotent (unipotentLog T) :=
  isNilpotent_nilLog (g := (unit_aux h).unit) h

lemma exp_unipotentLog (h : IsNilpotent (T-1)) : exp (unipotentLog T) = T := by
  rw [exp_eq_nil (isNilpotent_unipotentLog h)]
  exact congrArg Units.val (nilExp_nilLog (g := (unit_aux h).unit) h)

lemma unipotentLog_exp (h : IsNilpotent N) : unipotentLog (exp N) = N := by
  rw [exp_eq_nil h]
  exact nilLog_nilExp h

lemma unipotentLog_pow (h : IsNilpotent (T-1)) (e : ℕ) :
    unipotentLog (T ^ e) = (e : ℂ) • unipotentLog T := by
  nth_rw 1 [← exp_unipotentLog h]
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
  exact unipotentLog_exp ((isNilpotent_unipotentLog h).smul _)

/-! ## covers -/

lemma IsUnipotentCover.pos (h : IsUnipotentCover T d) : 0 < d := h.1

lemma IsUnipotentCover.ne (h : IsUnipotentCover T d) : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'

lemma IsUnipotentCover.quasi (h : IsUnipotentCover T d) : IsQuasiUnipotent T := ⟨_, h⟩

lemma IsQuasiUnipotent.isUnit (h : IsQuasiUnipotent T) : IsUnit T := by
  obtain ⟨d,hd⟩ := h
  exact (isUnit_pow_iff hd.pos.ne').mp (unit_aux hd.2)

lemma IsUnipotentCover.of_log (hd : 0 < d) (nil : IsNilpotent N) (hexp : exp N = T ^ d) :
    IsUnipotentCover T d :=
  ⟨hd, hexp ▸ exp_unip nil⟩

lemma IsUnipotentCover.mul (h : IsUnipotentCover T d) (he : 0 < e) : IsUnipotentCover T (d * e) := by
  refine .of_log (Nat.mul_pos h.pos he) ((isNilpotent_unipotentLog h.2).smul (e : ℂ)) ?_
  rw [Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, exp_unipotentLog h.2, pow_mul]

lemma IsUnipotentCover.of_dvd (h : IsUnipotentCover T d) (he : 0 < e) (hd : d ∣ e) : IsUnipotentCover T e := by
  obtain ⟨e,rfl⟩ := hd
  exact h.mul (Nat.pos_of_mul_pos_left he)

lemma IsQuasiUnipotent.common (h : IsQuasiUnipotent T) (h' : IsQuasiUnipotent T') :
    ∃ d, IsUnipotentCover T d ∧ IsUnipotentCover T' d := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := h'
  exact ⟨d*e,hd.mul he.pos, mul_comm e d ▸ he.mul hd.pos⟩

/-! ## logarithm and uniqueness -/

private lemma scaled (h : ∃ d, IsUnipotentCover T d) :
    (h.choose : ℂ) • logarithm T = unipotentLog (T ^ h.choose) := by
  rw [logarithm, dite_eq_left (show IsQuasiUnipotent T from h), Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
  exact smul_inv_smul₀ (by exact_mod_cast h.choose_spec.pos.ne') _

lemma IsUnipotentCover.smul_logarithm (h : IsUnipotentCover T d) :
    (d : ℂ) • logarithm T = unipotentLog (T ^ d) := by
  have q : ∃ d, IsUnipotentCover T d := h.quasi
  apply smul_right_injective _ q.choose_spec.ne
  dsimp only
  rw [smul_comm, scaled q, ← unipotentLog_pow q.choose_spec.2, ← unipotentLog_pow h.2,
    ← pow_mul, ← pow_mul, mul_comm]

lemma IsUnipotentCover.logarithm_eq (h : IsUnipotentCover T d) :
    logarithm T = (d : ℂ)⁻¹ • unipotentLog (T ^ d) := by
  rw [← h.smul_logarithm, inv_smul_smul₀ h.ne]

lemma logarithm_nil (T : Matrix n n ℂ) : IsNilpotent (logarithm T) := by
  by_cases h : IsQuasiUnipotent T
  · obtain ⟨d,hd⟩ := h
    rw [hd.logarithm_eq]
    exact (isNilpotent_unipotentLog hd.2).smul _
  rw [logarithm, dite_eq_right h]
  exact .zero

lemma IsUnipotentCover.exp_logarithm (h : IsUnipotentCover T d) :
    exp ((d : ℂ) • logarithm T) = T ^ d := by
  rw [h.smul_logarithm, exp_unipotentLog h.2]

/-- Recognize a nilpotent logarithm. -/
lemma eq_smul_logarithm (hd : 0 < d) (nil : IsNilpotent N) (hexp : exp N = T ^ d) :
    N = (d : ℂ) • logarithm T := by
  rw [(IsUnipotentCover.of_log hd nil hexp).smul_logarithm, ← hexp, unipotentLog_exp nil]

/-- `logarithm` commutes with powers of a quasi-unipotent. -/
lemma IsQuasiUnipotent.logarithm_pow (h : IsQuasiUnipotent T) (e : ℕ) :
    logarithm (T ^ e) = (e : ℂ) • logarithm T := by
  obtain ⟨d,hd⟩ := h
  symm
  apply smul_right_injective _ hd.ne
  dsimp only
  refine eq_smul_logarithm hd.pos (((logarithm_nil _).smul _).smul _) ?_
  rw [smul_comm, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, hd.exp_logarithm,
    ← pow_mul, ← pow_mul, Nat.mul_comm]

lemma one_quasi : IsQuasiUnipotent (1 : Matrix n n ℂ) :=
  ⟨1, by decide, by simp⟩

lemma logarithm_one : logarithm (1 : Matrix n n ℂ) = 0 := by
  simpa using (eq_smul_logarithm (T := (1 : Matrix n n ℂ))
    (d := 1) (by decide) IsNilpotent.zero (by simp)).symm

/-! ## preservation and rationality -/

lemma logarithm_mem (S : Subalgebra ℚ (Matrix n n ℂ)) (h : T ∈ S) :
    logarithm T ∈ S := by
  rw [logarithm]
  split
  · exact S.smul_mem (S.sum_mem (fun _ _ => S.smul_mem
      (S.pow_mem (S.sub_mem (S.pow_mem h _) S.one_mem) _) _)) _
  · exact S.zero_mem

lemma logarithm_rational (h : IsRationalPoint ℚ T) : IsRationalPoint ℚ (logarithm T) := by
  intro σ hσ
  let s : ℂ →ₐ[ℚ] ℂ := { σ.toRingHom with commutes' := hσ }
  exact logarithm_mem (s.mapMatrix.equalizer (.id ℚ (Matrix n n ℂ))) (h σ hσ)

lemma logarithm_preserve {S : Submodule ℂ (n → ℂ)} (h : S.map T.mulVecLin ≤ S) :
    S.map (logarithm T).mulVecLin ≤ S :=
  MatStable.map_le (logarithm_mem ((matStabilizer S).restrictScalars ℚ)
    (matStable_iff_map_le.mpr h))

/-! ## intertwining -/

variable {f : Matrix m n ℂ}

-- Compare Trellis.commute_power in One.M.Exact.Sync; avoid heavier import.
private lemma power (h : f * T = T' * f) (d : ℕ) : f * T^d = T'^d * f := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, pow_succ]; exact msq_mul ih h

lemma logarithm_intertwine (h : IsQuasiUnipotent T) (h' : IsQuasiUnipotent T') (he : f * T = T' * f) :
    f * logarithm T = logarithm T' * f := by
  obtain ⟨d,hd,hd'⟩ := h.common h'
  rw [hd.logarithm_eq, hd'.logarithm_eq, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (_ • ·) (MixedTate.PathSpan.nilLog_intertwine
    (g := (unit_aux hd.2).unit) (h := (unit_aux hd'.2).unit) hd.2 hd'.2 (power he d))

-- See also Canonical.commute_log (independent).
lemma commute_logarithm (T : Matrix n n ℂ) : Commute T (logarithm T) := by
  by_cases h : IsQuasiUnipotent T
  · exact logarithm_intertwine h h rfl
  · rw [logarithm, dite_eq_right h]; exact Commute.zero_right _

lemma IsUnipotentCover.of_injective (h : IsUnipotentCover T' d)
    (he : f * T = T' * f) (hi : Function.Injective f.mulVec) : IsUnipotentCover T d := by
  obtain ⟨hd,k,hk⟩ := h
  have e : f * (T^d - 1) = (T'^d - 1) * f := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, power he]
  exact ⟨hd,k,mat_cancel_left hi (by rw [power e,hk,Matrix.zero_mul,Matrix.mul_zero])⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
