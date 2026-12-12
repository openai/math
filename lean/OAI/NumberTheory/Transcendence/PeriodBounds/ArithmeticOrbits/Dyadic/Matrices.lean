module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Comparison

/-!
# Some matrix-on-label calculations

Supporting PP applications. In particular for mean proof (Gap).
Project credits; follows DigitWindows.Panel and DigitWindows.Drop;
compare also `frame_twin` in LocalEstimates.Watt.Dial (with relay_symm).
-/
public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open DigitWindows Matrix

variable [Digit] {I J H : Type}

local notation "Z" => ℤ_[Digit.val]

namespace DigitWindows

variable [Fintype I] (K : Region)

lemma copP_one [DecidableEq I] :
    copP K (1 : Matrix I I Z) = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun x => ?_
  rw [copP, dbl_one, opP_eq, dropP, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),
    op_apply, one_mulVec]
  rfl

lemma copP_mul [Fintype J] (M : Matrix H J Z) (N : Matrix J I Z) :
    copP K (M * N) = (copP K M).comp (copP K N) := by
  refine AddMonoidHom.ext fun x => ?_
  simp only [AddMonoidHom.comp_apply, copP, dbl_mul, opP_eq, dropP, op_apply,
    mulVec_mulVec]
  rw [Matrix.map_mul]

lemma copP_add (M N : Matrix J I Z) :
    copP K (M + N) = copP K M + copP K N := by
  refine AddMonoidHom.ext fun x => ?_
  simp only [AddMonoidHom.add_apply, copP, dbl, Matrix.add_kronecker, opP_eq, dropP,
    op_apply]
  rw [Matrix.map_add, add_mulVec]
  exact _root_.map_add _

lemma copP_zero : copP K (0 : Matrix J I Z) = 0 :=
  (AddMonoidHom.mk' (copP K) (copP_add K)).map_zero

lemma copP_sum (s : Finset H) (M : H → Matrix J I Z) :
    copP K (∑ i ∈ s, M i) = ∑ i ∈ s, copP K (M i) :=
  map_sum (AddMonoidHom.mk' (copP K) (copP_add K)) ..

lemma copP_nsmul (n : ℕ) (M : Matrix J I Z) :
    copP K (n • M) = n • copP K M :=
  map_nsmul (AddMonoidHom.mk' (copP K) (copP_add K)) ..

lemma wordUp_wordDown (L : Region) (h : L.len ≤ K.len) (x : Word K) :
    wordUp L K (wordDown K L x) = Digit.val ^ (K.len-L.len) • x := by
  rw [wordUp_eq h, wordDown_eq h]
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  change DigitRing.high h (DigitRing.low h _) = _
  rw [map_intCast, DigitRing.high_intCast, nsmul_eq_mul, Nat.cast_pow]

lemma copP_through (L : Region) (h : L.len ≤ K.len) (M : Matrix J I Z) :
    copP K (((Digit.val : Z) ^ (K.len-L.len)) • M) =
      (rise _ L K).comp ((fall _ K L).comp (copP K M)) := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, copP_nsmul]
  exact AddMonoidHom.ext fun x => funext fun j => (wordUp_wordDown K L h _).symm

end DigitWindows

lemma SchwarzBounds.relay_symm [Fintype I] [DecidableEq I] (K : Region) (g : GL I Z) :
    (relay K g).symm.toAddMonoidHom = copP K g⁻¹.valᵀ := by
  refine AddMonoidHom.ext fun x => ?_
  change (relay K g).symm x = _
  rw [relay, AddEquiv.symm_symm, ccontraAdd_apply, ccontra_cop, ← map_inv, copP_eq]
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds
