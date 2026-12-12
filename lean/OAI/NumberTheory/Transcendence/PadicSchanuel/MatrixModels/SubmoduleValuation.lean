module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.ReadingLattice

/-!
# A valuation pairing on states and submodules

Pair a unit-band state with a submodule using the length of the meet with its
measurement. Prove monotonicity, supermodularity and comparison under injective
transport.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Growth

open LimitState
open scoped Alphabet

variable {ι : Type} {L : ℕ} {b : ι → ℕ}
  {I J : Type} [Fintype I] [Fintype J]

namespace CompatibleRadixScale

/-! ## Real quantities -/

lemma real_width {s : Scale ι} (w : CompatibleRadixScale s b) (I : Type) [Fintype I] :
    ∃ v : ℝ, s.eval (fun i ↦ width (ComplexDigits (b i) I)) = algebraMap ℝ _ v := by
  obtain ⟨t, ht⟩ := w.lim
  refine ⟨Nat.card I * (2*t*Real.log 2), s.eval_tendsto_iff.mpr ?_⟩
  refine (((ht.const_mul 2).mul_const _).const_mul _).congr fun i ↦ ?_
  rw [ComplexDigits.width_eq]
  ring

section

variable {B : ScaledFamily ι} [StateSpace.Facts] (w : CompatibleRadixScale B.toScale b)
include w

lemma real_length (x : Register B b I) :
    algebraMap ℝ _ x.length.toReal = x.length := by
  obtain ⟨l, u, hx⟩ := x.exists_band
  obtain ⟨v, hv⟩ : ∃ v : ℝ,
      B.mass (fun i ↦ ComplexDigits (b i) I) = algebraMap ℝ _ v := w.real_width I
  have hl := length_mono hx.lower
  have hu := length_mono hx.upper
  rw [length_anchor, hv, ← map_mul] at hl hu
  exact (trim_bounded hl hu).symm

lemma real_valAt (x : Register B b I) (P : ∀ i, Port L (b i) I) :
    algebraMap ℝ _ (valAt x P) = (x ⊓ reading B P 1).length :=
  w.real_length _

lemma valAt_mono_left {x y : Register B b I} (h : x ≤ y) (P : ∀ i, Port L (b i) I) :
    valAt x P ≤ valAt y P := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  rw [w.real_valAt, w.real_valAt]
  exact length_mono (inf_le_inf_right _ h)

lemma valAt_le_length (x : Register B b I) (P : ∀ i, Port L (b i) I) :
    valAt x P ≤ x.length.toReal := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  rw [w.real_valAt, w.real_length]
  exact length_mono inf_le_left

end

variable [Fact L.Prime]

lemma real_portVolume {s : Scale ι} (w : CompatibleRadixScale s b) (P : ∀ i, Port L (b i) I) :
    algebraMap ℝ _ (portVolume s P) = volumeHt s P := by
  have hlo : algebraMap ℝ _ 0 ≤ volumeHt s P := by
    rw [map_zero]
    exact s.eval_nonneg (.of_forall fun _ ↦ mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
  obtain ⟨v, hv⟩ := w.real_width I
  have hhi : volumeHt s P ≤ algebraMap ℝ _ v := by
    rw [← hv]
    apply s.eval_mono
    refine .of_forall fun i ↦ ?_
    rw [width, show (2 : ℝ) = ↑(2 : ℕ) by simp, ← Real.log_pow]
    apply Real.log_le_log
    · have : 0 < Nat.card (P i) := Nat.card_pos
      positivity
    · rw [← Nat.cast_pow, Nat.cast_le, Nat.card_fun, Nat.card_prod, Nat.card_zmod]
      rw [← sq, pow_right_comm]
      have h : Nat.card (P i) ≤ Nat.card (Wire L (b i) I) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
      rw [card_wire] at h
      exact Nat.pow_le_pow_left (h.trans (Nat.pow_le_pow_left (pow_depth_le ..) _)) _
  exact (trim_bounded hlo hhi).symm

end CompatibleRadixScale

omit [Fintype I] in
lemma volumeHt_congr {s : Scale ι}
    {P P' : ∀ i, Port L (b i) I} (h : ∀ᶠ i in s.U, P i = P' i) :
    volumeHt s P = volumeHt s P' :=
  s.eval_congr (h.mono fun _ hi ↦ by rw [hi])

omit [Fintype I] in
lemma portVolume_congr {s : Scale ι}
    {P P' : ∀ i, Port L (b i) I} (h : ∀ᶠ i in s.U, P i = P' i) :
    portVolume s P = portVolume s P' :=
  congrArg RealGerm.toReal (volumeHt_congr h)

omit [Fintype I] in
lemma volumeHt_bot (s : Scale ι) :
    volumeHt s (fun i ↦ (⊥ : Port L (b i) I)) = 0 := by simp [volumeHt]

omit [Fintype I] in
lemma portVolume_bot (s : Scale ι) :
    portVolume s (fun i ↦ (⊥ : Port L (b i) I)) = 0 := by
  rw [portVolume, volumeHt_bot, ← map_zero (algebraMap ℝ _), RealGerm.toReal_ofReal]

namespace CompatibleRadixScale

variable [Fact L.Prime]

lemma tendsto_portVolume {s : Scale ι} (w : CompatibleRadixScale s b) (P : ∀ i, Port L (b i) I) :
    Tendsto (fun i ↦ s.weight i * (2 * Real.log (Nat.card (P i)))) s.U
      (𝓝 (portVolume s P)) :=
  s.eval_tendsto_iff.mp (w.real_portVolume P).symm

variable {B : ScaledFamily ι} [StateSpace.Facts] [HasSubmoduleCharts]
  {x : Register B b I} {y : Register B b J}
  {P P' : ∀ i, Port L (b i) I} {Q : ∀ i, Port L (b i) J}
  {M : ∀ i, Matrix J I (R L (b i))}
variable (w : CompatibleRadixScale B.toScale b)
include w

lemma valAt_mono (x : Register B b I) (h : ∀ᶠ i in B.U, P i ≤ P' i) :
    valAt x P ≤ valAt x P' := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  rw [w.real_valAt, w.real_valAt]
  exact length_mono (inf_le_inf_left _ (w.reading_mono zero_le_one h))

lemma valAt_congr (x : Register B b I) (h : ∀ᶠ i in B.U, P i = P' i) :
    valAt x P = valAt x P' :=
  le_antisymm (w.valAt_mono x (h.mono fun _ hi ↦ hi.le))
    (w.valAt_mono x (h.mono fun _ hi ↦ hi.ge))

variable (L) in
lemma valAt_bot (hx : x.Band 0 1) :
    valAt x (fun i ↦ (⊥ : Port L (b i) I)) = 0 := by
  apply (algebraMap_strictMono (RealGerm B.U)).injective
  rw [w.real_valAt, w.reading_bot _ _ zero_le_one, inf_eq_right.mpr hx.lower,
    length_anchor, map_zero, zero_mul]

variable (L) in
lemma valAt_top (hx : x.Band 0 1) :
    valAt x (fun i ↦ (⊤ : Port L (b i) I)) = x.length.toReal := by
  rw [valAt, w.reading_top _ _ zero_le_one, inf_eq_left.mpr hx.upper]

lemma valAt_nonneg (hx : x.Band 0 1) (P : ∀ i, Port L (b i) I) :
    0 ≤ valAt x P :=
  (w.valAt_bot L hx).ge.trans (w.valAt_mono _ (.of_forall fun _ ↦ bot_le))

lemma valAt_le_volume (x : Register B b I) (P : ∀ i, Port L (b i) I) :
    valAt x P ≤ portVolume B.toScale P := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  rw [w.real_valAt, w.real_portVolume, ← w.length_reading_one]
  exact length_mono inf_le_right

lemma valAt_super (x : Register B b I) (P P' : ∀ i, Port L (b i) I) :
    valAt x P + valAt x P' ≤
      valAt x (fun i ↦ P i ⊓ P' i) + valAt x (fun i ↦ P i ⊔ P' i) := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  simp_rw [map_add, w.real_valAt]
  rw [w.reading_sup _ _ zero_le_one, w.reading_inf _ _ zero_le_one, ← LimitState.valuation]
  apply add_le_add
  · exact length_mono <| le_inf (inf_le_left.trans inf_le_left)
      (inf_le_inf inf_le_right inf_le_right)
  · exact length_mono <| sup_le (inf_le_inf_left _ le_sup_left)
      (inf_le_inf_left _ le_sup_right)

lemma valAt_diff_le (x : Register B b I) (h : ∀ᶠ i in B.U, P i ≤ P' i) :
    valAt x P' - valAt x P ≤ portVolume B.toScale P' - portVolume B.toScale P := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  simp_rw [map_sub, w.real_valAt, w.real_portVolume, ← w.length_reading_one]
  have d := D_mono_left (w.reading_mono zero_le_one h) x
  rw [D_via_inf, D_via_inf, inf_comm _ x, inf_comm _ x] at d
  linarith

lemma valAt_relabel [HasMatrixPermutationModels] [DecidableEq I]
    (g : ∀ i, GL I (R L (b i))) (x : Register B b I) (P : ∀ i, Port L (b i) I) :
    valAt (relabel (fun i ↦ fly (g i)) x)
        (fun i ↦ (P i).map (g i).val.mulVecLin) = valAt x P := by
  rw [valAt, ← w.relabel_reading g P zero_le_one, ← relabel_inf (w.qiso_fly g),
    length_relabel (w.qiso_fly g), valAt]

lemma valAt_matrixPreimage (M : ∀ i, Matrix J I (R L (b i)))
    (hy : y.Band 0 1) (P : ∀ i, Port L (b i) I) :
    valAt (matrixPreimage M 1 y) P =
      valAt y (fun i ↦ (P i).map (M i).mulVecLin) +
        portVolume B.toScale (fun i ↦ P i ⊓ LinearMap.ker (M i).mulVecLin) := by
  apply (algebraMap_strictMono (RealGerm B.U)).injective
  rw [map_add, w.real_valAt, w.real_valAt, w.real_portVolume, inf_comm, inf_comm y]
  have h := w.v_transfer M (w.reading_band_one P).upper hy.lower
  rw [w.matrixImage_reading M P zero_le_one, w.length_reading_one, w.length_reading_one] at h
  have v := volumeHt_transfer B.toScale (fun i ↦ (M i).mulVecLin) P (fun _ ↦ ⊥)
  simp only [Submodule.comap_bot, inf_bot_eq, volumeHt_bot, add_zero] at v
  rw [← v] at h
  apply (add_right_cancel (b := volumeHt B.toScale (fun i ↦ (P i).map (M i).mulVecLin)))
  rw [h]
  abel

lemma valAt_matrixPreimage_of_injective
    (hM : ∀ᶠ i in B.U, Function.Injective (M i).mulVecLin)
    (hy : y.Band 0 1) (P : ∀ i, Port L (b i) I) :
    valAt (matrixPreimage M 1 y) P = valAt y (fun i ↦ (P i).map (M i).mulVecLin) := by
  rw [w.valAt_matrixPreimage _ hy, portVolume_congr (P' := fun _ ↦ ⊥) ?_, portVolume_bot, add_zero]
  exact hM.mono fun i hi ↦ by rw [LinearMap.ker_eq_bot.mpr hi, inf_bot_eq]

lemma valAt_le_of_injective
    (hM : ∀ᶠ i in B.U, Function.Injective (M i).mulVecLin)
    (hx : x.Band 0 1) (hy : y.Band 0 1) (h : MapsByApproximateAction M x y) (P : ∀ i, Port L (b i) I) :
    valAt x P ≤ valAt y (fun i ↦ (P i).map (M i).mulVecLin) :=
  (w.valAt_mono_left (h.le_matrixPreimage hx.upper) P).trans_eq (w.valAt_matrixPreimage_of_injective hM hy P)

lemma length_matrixPreimage_of_injective
    (hM : ∀ᶠ i in B.U, Function.Injective (M i).mulVecLin) (hy : y.Band 0 1) :
    (matrixPreimage M 1 y).length.toReal = valAt y (fun i ↦ LinearMap.range (M i).mulVecLin) := by
  rw [← w.valAt_top L (w.band_matrixPreimage M hy), w.valAt_matrixPreimage_of_injective hM hy]
  simp

lemma length_le_of_injective
    (hM : ∀ᶠ i in B.U, Function.Injective (M i).mulVecLin)
    (hx : x.Band 0 1) (hy : y.Band 0 1) (h : MapsByApproximateAction M x y) :
    x.length.toReal ≤ valAt y (fun i ↦ LinearMap.range (M i).mulVecLin) := by
  rw [← w.valAt_top L hx]
  exact (w.valAt_le_of_injective hM hx hy h _).trans_eq (by simp)

lemma valAt_matrixImage
    (M : ∀ i, Matrix J I (R L (b i)))
    (hx : x.Band 0 1) (Q : ∀ i, Port L (b i) J) :
    valAt (matrixImage M 0 x) Q =
      valAt x (fun i ↦ (Q i).comap (M i).mulVecLin) -
        valAt x (fun i ↦ LinearMap.ker (M i).mulVecLin) := by
  have h (Q : ∀ i, Port L (b i) J) :
      valAt x (fun i ↦ (Q i).comap (M i).mulVecLin) + (matrixImage M 0 x).length.toReal =
        x.length.toReal + valAt (matrixImage M 0 x) Q := by
    apply (algebraMap_strictMono (RealGerm B.U)).injective
    rw [map_add, map_add, w.real_valAt, w.real_valAt, w.real_length, w.real_length,
      ← w.matrixPreimage_reading M Q zero_le_one]
    exact w.v_transfer M hx.upper (w.reading_band_one Q).lower
  have h0 := h (fun _ ↦ ⊥)
  rw [w.valAt_bot _ (w.band_matrixImage M hx)] at h0
  simp only [Submodule.comap_bot] at h0
  linarith [h Q]

end CompatibleRadixScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
