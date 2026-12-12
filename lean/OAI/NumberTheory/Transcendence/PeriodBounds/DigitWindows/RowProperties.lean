module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.WordDefinitions
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.ImageSizes

/-!
# Digit-band cuts and evaluation rows

See also Vec in Modularity.LLC.ModelMark: adapting inc_reduce
and similarly a range computation (here using digit cuts).
See also the Score/Caster measures of scalar cuts in LocalEstimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows

open Function

section
variable [Digit]
local notation "p" => Digit.val

namespace PairedData

variable {I J : Type}

open scoped Matrix

section Unsigned
variable (K : Region)

lemma char_serial [Fintype I] (x w : Columns I K) :
    (serial I K).char x w = QZ.ofZMod _ (x ⬝ᵥ w) := by
  unfold serial
  rw [char_pi, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun _ _ => char_word ..

variable [Finite I] [Finite J]

lemma tr_op (M : Matrix J I (Word K)) :
    tr (serial I K) (serial J K) (op M) = op Mᵀ := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  refine (tr_eq_iff ..).mpr fun x w => ?_
  rw [char_serial, char_serial, op_apply, op_apply, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]

lemma tr_cop_unsigned (M : Matrix J I (Word K)) :
    tr (serial (I × Bool) K) (serial (J × Bool) K) (cop M) = cop Mᵀ := by
  rw [cop, tr_op, transpose_dbl]
  rfl

lemma tr_opP (M : Matrix J I (PadicInt p)) :
    tr (serial I K) (serial J K) (opP K M) = opP K Mᵀ :=
  tr_op K (dropP K M)

lemma tr_opZ (M : Matrix J I ℤ) :
    tr (serial I K) (serial J K) (opZ K M) = opZ K Mᵀ :=
  tr_op K (dropZ K M)

end Unsigned

/-! ## Cuts -/

lemma high_char {m n : ℕ} (h : m ≤ n) (x : DigitRing m) :
    QZ.ofZMod _ (DigitRing.high h x) = QZ.ofZMod _ x := by
  rw [← QZ.ofZMod_toLevel _ (pow_dvd_pow p h) x]
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  rw [DigitRing.high_intCast, QZ.toLevel_intCast, Nat.pow_div h (NeZero.pos p), Nat.cast_pow, mul_comm]

lemma digit_char (b : Bool) (K L : Region) (x : Word L) (w : Word K) :
    (wordSigned b K).char (wordUp L K x) w =
      (wordSigned b L).char x (wordDown K L w) := by
  by_cases h : L.len ≤ K.len
  · rw [char_wordSigned, char_wordSigned, wordUp_eq h, wordDown_eq h]
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective w
    rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_intCast, mul_comm x,
      mul_comm (DigitRing.high _ x), ← zsmul_eq_mul, ← zsmul_eq_mul, ← map_zsmul, high_char]
  · simp [wordDown, wordUp, h]

lemma digit_rev (b : Bool) (K L : Region) (x : Word L) (w : Word K) :
    (wordSigned b K).char (wordDown L K x) w =
      (wordSigned b L).char x (wordUp K L w) := by
  have sym (M : Region) (a c : Word M) :
      (wordSigned b M).char a c = (wordSigned b M).char c a := by
    rw [char_wordSigned, char_wordSigned, mul_comm]
  rw [sym, ← digit_char, sym]

variable (I) [Finite I]

section
variable {I} (σ : I → Bool)

lemma tr_fall_signed (K L : Region) :
    tr (pi fun i => wordSigned (σ i) K) (pi fun i => wordSigned (σ i) L)
      (fall I K L) = rise I L K := by
  let := Fintype.ofFinite I
  refine (tr_eq_iff ..).mpr fun x w => ?_
  rw [char_pi, char_pi]
  exact Finset.sum_congr rfl fun _ _ => digit_char ..

lemma tr_rise_signed (K L : Region) :
    tr (pi fun i => wordSigned (σ i) K) (pi fun i => wordSigned (σ i) L)
      (rise I K L) = fall I L K := by
  let := Fintype.ofFinite I
  refine (tr_eq_iff ..).mpr fun x w => ?_
  rw [char_pi, char_pi]
  exact Finset.sum_congr rfl fun _ _ => digit_rev ..

end

lemma tr_fall (K L : Region) :
    tr (serial I K) (serial I L) (fall I K L) = rise I L K :=
  tr_fall_signed (fun _ => false) K L

lemma tr_rise (K L : Region) :
    tr (serial I K) (serial I L) (rise I K L) = fall I L K :=
  tr_rise_signed (fun _ => false) K L

lemma tr_cfall (K L : Region) :
    tr (stereo I K) (stereo I L) (fall _ K L) = rise _ L K :=
  tr_fall_signed Prod.snd K L

lemma tr_crise (K L : Region) :
    tr (stereo I K) (stereo I L) (rise _ K L) = fall _ L K :=
  tr_rise_signed Prod.snd K L

end PairedData

section Powers

variable (I : Type)

lemma rise_fall {K L : Region} (h : L.len ≤ K.len) (x : Columns I K) :
    rise I L K (fall I K L x) = p ^ (K.len - L.len) • x := by
  funext i
  rw [rise, fall, up_apply, down_apply, wordUp_eq h, wordDown_eq h, Pi.smul_apply]
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective (x i)
  rw [← hz, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_intCast,
    DigitRing.high_intCast, nsmul_eq_mul, Nat.cast_pow]

lemma range_rise {L K : Region} (h : L.len ≤ K.len) :
    (rise I L K).range = multiples I K (K.len - L.len) := by
  have h' : DigitBand.Shorter (L.all I) (K.all I) := fun _ => h
  rw [multiples,
    ← show (rise I L K).comp (fall I K L) = nsmulAddMonoidHom (p ^ (K.len - L.len)) from
      AddMonoidHom.ext (rise_fall I h),
    AddMonoidHom.range_comp,
    show (fall I K L).range = ⊤ from AddMonoidHom.range_eq_top.mpr h'.surj, ← AddMonoidHom.range_eq_map]

omit [Digit] in
private lemma exists_region (j : ℕ) : ∃ L : Region, L.len = j :=
  ⟨⟨0,j,by positivity⟩,by simp [Region.len]⟩

lemma killed_iff {K : Region} {j : ℕ} (hj : j ≤ K.len) (x : Columns I K) :
    p ^ j • x = 0 ↔ x ∈ multiples I K (K.len - j) := by
  obtain ⟨L,rfl⟩ := exists_region j
  obtain ⟨H,hH⟩ := exists_region (K.len - L.len)
  have w : DigitBand.Widths (K.all I) (H.all I) (L.all I) :=
    fun _ => show K.len = H.len + L.len by omega
  rw [← range_rise I hj,
    show p ^ L.len • x = rise I H K (fall I K H x) by rw [rise_fall I (by omega)]; congr 2; omega]
  exact (map_eq_zero_iff (rise I H K) w.lo.inj).trans (w.exact x)

variable [Finite I]

lemma multiples_size {K : Region} {j : ℕ} (hj : j ≤ K.len) :
    Real.log (Nat.card (multiples I K j)) =
      Nat.card I * ((K.len - j : ℕ) * Real.log p) := by
  obtain ⟨H,hH⟩ := exists_region (K.len - j)
  have hw : H.len ≤ K.len := by omega
  have h : DigitBand.Shorter (H.all I) (K.all I) := fun _ => hw
  have e : Columns I H ≃ (rise I H K).range := Equiv.ofInjective _ h.inj
  rw [show multiples I K j = _ by simpa [hH,Nat.sub_sub_self hj] using (range_rise I hw).symm,
    ← Nat.card_congr e, Nat.card_fun, show Nat.card (Word H) = p ^ H.len from Nat.card_zmod _,
    hH, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]

lemma multiples_strict [Nonempty I] {K : Region} {j j' : ℕ} (h : j < j') (hj : j' ≤ K.len) :
    multiples I K j' < multiples I K j := by
  have s : Real.log (Nat.card (multiples I K j')) < Real.log (Nat.card (multiples I K j)) := by
    rw [multiples_size I hj, multiples_size I (h.le.trans hj)]
    exact mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right (by exact_mod_cast show K.len-j' < K.len-j by omega)
        (Real.log_pos (by exact_mod_cast Digit.prime.one_lt))) (by exact_mod_cast Nat.card_pos)
  apply lt_of_le_of_ne _ (fun e => s.ne (by rw [e]))
  rintro _ ⟨x,rfl⟩
  exact ⟨p ^ (j'-j) • x,
    by rw [nsmulAddMonoidHom_apply, nsmulAddMonoidHom_apply, ← mul_smul, ← pow_add,
      Nat.add_sub_of_le h.le]⟩

lemma powerCuts (K : Region) : PowerCuts I K where
  split {L H} h := by
    have w : DigitBand.Widths (K.all I) (H.all I) (L.all I) :=
      fun _ => h.trans (add_comm ..)
    exact ⟨w.hi.inj, by rw [range_rise I (by omega), show K.len-L.len = H.len by omega],
      w.exact, w.lo.surj⟩
  killed := killed_iff I
  size := multiples_size I
  strict h := multiples_strict I h

end Powers

section Evaluation

lemma evaluationBound {n : ℕ} (a : Fin n → ℤ) : EvaluationBound a where
  evaluate K x i := by
    rw [opZ_eq, op_apply]
    simp [Matrix.mulVec, dotProduct, dropZ, Matrix.vandermonde_apply]
  determinant := Matrix.det_vandermonde _
  joint ha K := by
    have h := Matrix.det_vandermonde_ne_zero_iff.mpr ha
    rw [← AddSubgroup.index_range]
    exact ⟨h, Nat.le_of_dvd (pow_pos Digit.prime.pos _) (opZ_part K _ h)⟩

lemma nonzero_kernel (d : ℕ) (hd : 0 < d) :
    ∃ a : Fin (d+1) → ℤ, Injective a ∧ a 0 = 0 ∧
      ∀ K : Region, 0 < K.len → ∃ x ≠ 0, opZ K (Matrix.vandermonde a) x = 0 := by
  have hp := Digit.prime.pos
  let a : Fin (d+1) → ℤ := fun i => i.val * (p : ℤ)
  have ha : Injective a := fun _ _ e =>
    Fin.ext (Int.ofNat_inj.mp (mul_right_cancel₀ (by positivity) e))
  refine ⟨a, ha, by simp [a], fun K hK => ?_⟩

  let z := p ^ (K.len - 1)
  have zpos : 0 < z := by unfold z; positivity
  have nz : (z : Word K) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt zpos (pow_lt_pow_right₀ Digit.prime.one_lt (by omega))
  let j : Fin (d+1) := ⟨1,by omega⟩

  refine ⟨Pi.single j z, by simpa using nz, ?_⟩
  funext i
  rw [(evaluationBound a).evaluate, Pi.zero_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, show j.val = 1 from rfl, pow_one]
    rw [show a i = (i.val : ℤ) * p from rfl, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      mul_assoc, ← Nat.cast_mul]
    rw [show p * z = p ^ K.len by unfold z; rw [← pow_succ', Nat.sub_add_cancel hK],
      ZMod.natCast_self, mul_zero]
  · intro i _ h
    rw [Pi.single_eq_of_ne h, mul_zero]

end Evaluation
end

theorem wordSolution : WordClaim :=
  fun [_] => ⟨powerCuts, fun _ => evaluationBound, nonzero_kernel⟩

section

open PairedData
open scoped Matrix

variable [Digit]

lemma effects (I J : Type) [Fintype I] [Fintype J]
    (K L : Region) : Effects I J K L where
  circle := QZ.ofZMod_apply _
  real := char_serial _
  signed := char_stereo _
  transpose := tr_char
  lower h x i := by
    rw [fall, down_apply, wordDown_eq h]
    exact DigitRing.low_val h (x i)
  upper h x i := by
    rw [rise, up_apply, wordUp_eq h]
    exact DigitRing.high_val h (x i)
  cut := ⟨tr_fall .., tr_rise ..⟩
  ccut := ⟨tr_cfall .., tr_crise ..⟩
  gate M := ⟨op_apply _, tr_op ..⟩
  cgate M := ⟨fun _ _ _ => by rw [cop, op_apply, ← mv_eq_mulVec,
    mv_dbl, mv_eq_mulVec, op_apply], tr_cop .., tr_cop_unsigned ..⟩
  reduction M := ⟨opP_eq .., copP_eq .., rfl⟩
  integral M := ⟨opP_int .., copP_int .., dropP_int ..⟩
  natural M := ⟨fall_opP _ _ _, rise_opP _ _ _⟩

private lemma echoes {H : Type} [Fintype H]
    {d : PairedData} {g : d.W →+ d.W} {f : d.X → d.X}
    (h : ∀ x, f x = tr d d g x) : Echoes H d g f where
  dual x w := by rw [h, tr_char]
  formula := char_pi _
  copies x w := by
    rw [char_pi, char_pi]
    simp only [Function.comp_apply, h, tr_char]

variable (I : Type) [Fintype I] [DecidableEq I]
  (K : Region) (g : GL I (Word K)) (H : Type)

private lemma contra_op (x) : contra (Word K) g x = op g⁻¹.valᵀ x := by
  rw [contra_eq, mv_eq_mulVec, op_apply]

private lemma contra_pointwise (x) (i : I) (h : H) :
    contra (H → Word K) g x i h = contra (Word K) g (fun j => x j h) i := by
  rw [contra_eq, contra_eq]
  exact congrFun (map_mv (Pi.evalAddMonoidHom (fun _ => Word K) h) id (by intros; rfl) g⁻¹.valᵀ x) i

lemma actionRules [Fintype H] : ActionRules I K g H where
  inverse _ := by
    rw [op_apply, op_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  cinverse _ := by
    rw [cop, cop, op_apply, op_apply, Matrix.mulVec_mulVec, ← dbl_mul, Units.inv_mul, dbl_one,
      Matrix.one_mulVec]
  apply := contra_op I K g
  capply := ccontra_cop g
  real := echoes fun _ => by rw [tr_op, contra_op]
  signed := echoes fun _ => by rw [tr_cop, ccontra_cop]
  unsigned := echoes fun _ => by rw [tr_cop_unsigned, ccontra_cop]
  pointwise := contra_pointwise I K g H
  cpointwise := contra_pointwise _ _ (dblGL g) _

end

theorem wordBookSolution : WordBook :=
  ⟨wordSolution, effects, actionRules⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows
