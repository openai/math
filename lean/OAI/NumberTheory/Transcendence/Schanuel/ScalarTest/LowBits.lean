module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Length
public import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Decoding

/-!
# Low-band decoder
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

variable [StateSpace.Facts] [DecodingBounds]
variable (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

omit [StateSpace.Facts] in
private theorem rawTest_lit (L : ι → ℕ) :
    ∃ B, ∀ i, (W.actionFamily i).Lit s B (W.rawTest s L i) := by
  obtain ⟨B,_,h⟩ := DecodingBounds.lit W.C
  exact ⟨B,fun i => h (W.actionFamily i) s (L i)⟩

omit [StateSpace.Facts] in
theorem rawTest_caps (L : ι → ℕ) : (W.rawTest s L).Caps 0 1 :=
  let ⟨_,h⟩ := W.rawTest_lit s L
  .of_forall fun i => (h i).caps

omit [StateSpace.Facts] in
theorem rawTest_wave (L : ι → ℕ) : W.Wave (W.rawTest s L) (fun _ => color s) := by
  obtain ⟨B,h⟩ := W.rawTest_lit s L
  exact wave (negligible_const M B) (.of_forall fun i => (h i).pay)

variable (hL : Broad M L)
include hL
variable {X : ι → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
  {x : StateFamily M.toScaledFamily X}

/-- The decoder, no quasi hypothesis. -/
theorem decode_raw (hx : x.Caps 0 1) (f : ∀ i, X i → Line (L i)) :
    StateFamily.defect f x (W.rawTest s L) = 0 ↔ W.Wave x (fun i => color s ∘ f i) := by
  obtain ⟨B,hb⟩ := W.rawTest_lit s L
  constructor
  · intro h
    have hd : M.Negligible (fun i => StateSpace.displacement (f i) (x i) (W.rawTest s L i)) := by
      unfold StateFamily.defect at h
      refine Scale.negligible_of_sq ((M.eval_const_mul _ (2*(1-0))).trans (by rw [h, mul_zero])) ?_
      filter_upwards [hx] with i hi
      exact StateSpace.displacement_sq_le _ hi.lower (hb i).caps.upper zero_le_one
    apply wave ((((W.rawTest_wave s L).negligible.const_mul 2).add (hd.const_mul 2)).add
      (negligible_const M (MatrixAction.carryPrice 6)))
    filter_upwards [hx] with i hi
    exact MatrixAction.pay_read _ s _ hi.lower (hb i).caps.lower
  · intro h
    refine le_antisymm ?_ (StateFamily.defect_nonneg ..)
    rw [← M.eval_zero]
    apply eval_absorb (B + 10) (h.negligible.add (negligible_const M (B + MatrixAction.carryPrice 6 + 10)))
    filter_upwards [hL,hx] with i hL hi
    rw [zero_add]
    exact (hb i).defect_le hL _ hi.lower

theorem rawTest_live : (W.rawTest s L).Admissible := by
  have hx := W.rawTest_caps s L
  have hw := W.rawTest_wave s L
  refine ⟨⟨0,1,hx⟩,(W.decode_raw s hL hx _).mpr hw,(W.decode_raw s hL hx _).mpr ?_⟩
  refine (wave_equiv (W.wave_carry hx (2+2) ?_)).mpr hw.neg
  refine .of_forall fun i a => ?_
  change color s (-a) - -color s a ∈ _ ∧ ‖color s (-a) - -color s a‖ ≤ _
  exact ⟨by simpa using color_sub_mem s 0 a, (norm_sub_le ..).trans
    (add_le_add (color_le ..) ((norm_neg _).trans_le (color_le ..)))⟩

theorem wick_represents : (W.rawTest s L).Represents (W.ray s L) :=
  (W.rawTest_live s hL).represents

theorem ray_band : (W.ray s L).Band 0 1 :=
  (W.wick_represents s hL).band (W.rawTest_caps s L)

theorem decode {a : LimitState M.toScaledFamily X} (hc : x.Caps 0 1) (hx : x.Represents a)
    {f : ∀ i, X i → Line (L i)} (hf : M.QuasiAdditive f) :
    LimitState.Map f a (W.ray s L) ↔ W.Wave x (fun i => color s ∘ f i) := by
  rw [LimitState.map_iff hf, ← hx.defect_eq (W.wick_represents s hL) hf]
  exact W.decode_raw s hL hc _

theorem ray_length : (W.ray s L).length = 1 := by
  obtain ⟨B,hb⟩ := W.rawTest_lit s L
  rw [← (W.wick_represents s hL).length_eq]
  refine le_antisymm ?_ ((W.rawTest_wave s L).length hL (W.rawTest_caps s L))
  refine (M.eval_mono (g := fun i => M.r i + B)
    (.of_forall fun i => (hb i).length)).trans_eq ?_
  rw [Scale.eval_add, DigitScale.eval_const, DigitScale.eval_r, add_zero]

theorem rawTest_sq : (W.rawTest s L).sq (StateFamily.anchor _ _ 0) = 1 := by
  obtain ⟨B,hb⟩ := W.rawTest_lit s L
  refine le_antisymm ?_ ((W.rawTest_wave s L).sq hL (W.rawTest_caps s L))
  refine (M.eval_mono (g := fun i => M.r i + B)
    (.of_forall fun i => (hb i).dist_sq)).trans_eq ?_
  rw [Scale.eval_add, DigitScale.eval_const, DigitScale.eval_r, add_zero]

theorem ray_le {x : StateFamily M.toScaledFamily (fun i => Line (L i))} {a}
    (hc : x.Caps 0 1) (hx : x.Represents a) :
    W.ray s L ≤ a ↔ W.Wave x (fun _ => color s) :=
  LimitState.map_id_iff.symm.trans (W.decode s hL hc hx .id)

theorem ray_inf : W.ray true L ⊓ W.ray false L = LimitState.anchor _ _ 0 := by
  have hb := W.ray_band true hL
  have hc := W.ray_band false hL
  symm
  apply LimitState.eq_of_length_le (hb.inf hc).lower
  have h := LimitState.valuation (W.ray true L) (W.ray false L)
  rw [W.ray_length _ hL, W.ray_length _ hL] at h
  rw [LimitState.length_anchor, map_zero, zero_mul]
  obtain ⟨x,hx,hd⟩ := (hb.sup hc).exists_rep
  have hh := double_length hL hd ((W.ray_le true hL hd hx).mp le_sup_left)
    ((W.ray_le false hL hd hx).mp le_sup_right)
  rw [hx.length_eq] at hh
  linarith

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
