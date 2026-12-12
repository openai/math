module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.SplitTateProfiles
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixTransport
import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MeasurementScales
import OAI.NumberTheory.Transcendence.Schanuel.Register.Coordinates

/-!
# Weight decomposition of split Tate profiles

We reduce initialization of split Tate profiles to initialization along a graded
chain. The reduction splits a profile into single-coordinate profiles, then
embeds each of those in a graded chain. The coordinate permutations preserve the
comparison with the arithmetic marking.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison

open OAI.NumberTheory.Transcendence.Schanuel
open Matrix Filter OAI.Analysis Specialization MovingFlags MatrixModels OAI.NumberTheory.Transcendence.Schanuel.Calibration OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

section

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p} {s : MeasurementStage j}
variable {L : ℕ} [Fact L.Prime] [HasMatrixPermutationModels]
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
variable [DecidableEq I] [DecidableEq J] [DecidableEq H]

section
variable (q : CyclotomicMarking s L) {w d : I → ℕ} (hw : ∀ i, w i ≤ s.N) (hd : ∀ i, d i ≤ w i)
include hw hd

/-- Integral arrows respecting weight and homogeneous in degree carry over to seeds. -/
public lemma arithmeticTateProfile_mapsByApproximateAction {v c : J → ℕ} (hv : ∀ j, v j ≤ s.N) (hc : ∀ j, c j ≤ v j)
    (A : Matrix I J ℤ) (hom : ∀ i j, A i j ≠ 0 → v j ≤ w i ∧ c j = d i) :
    MapsByApproximateAction (fun _ ↦ A.map (Int.castRingHom (R L _))) (arithmeticTateProfile q v c) (arithmeticTateProfile q w d) := by
  let M (i) := A.map (Int.castRingHom (R L (s.band i)))
  let g := markingChange q d
  let g' := markingChange q c
  let T := A.map (constGerm s.batch.U)
  let X := coincidentProfile (u := s.batch.U) v c 1
  let Y := coincidentProfile (u := s.batch.U) w d 1
  have hw' : PreservesWeights v w T := by
    intro i j hij
    have hz : A i j = 0 := by
      by_contra h
      have := (hom i j h).1
      beta_reduce at hij
      omega
    simp [T, hz]
  have ha : X.act.Arrow Y.act (T.map (glow _)) := by
    change PreservesFlag c d (1 * T.map (glow _) * 1)
    rw [Matrix.one_mul, Matrix.mul_one]
    intro i j hij
    have hz : A i j = 0 := by
      by_contra h
      have := (hom i j h).2
      beta_reduce at hij
      omega
    simp [T, hz]
  have h : X.Arrow s.K s.S Y T :=
    .strict (fun i j ↦ s.K.log.sub_const _) hw' ha ha
  have v₀ : MapsByApproximateAction M (geometricTateProfile s v c) (geometricTateProfile s w d) :=
    s.fits.maps_approximateAction_of_scaled L s.m (coincidentProfile_one_tame s hv hc s.K.dial) (coincidentProfile_one_tame s hw hd _) (h.dial _)
  have comm (i) : (g i).val * M i = M i * (g' i).val := by
    ext a b
    simp only [g, g', markingChange, beam_val, diagonal_mul, mul_diagonal]
    by_cases hz : A a b = 0
    · simp [M, hz]
    · rw [(hom a b hz).2, mul_comm]
  have vg : MapsByApproximateAction (fun i ↦ (g i).val) (geometricTateProfile s w d) (arithmeticTateProfile q w d) :=
    (s.mirrorWidth.relabel_fly_le g).mp le_rfl
  have vg' : MapsByApproximateAction (fun i ↦ (g' i)⁻¹.val) (arithmeticTateProfile q v c) (geometricTateProfile s v c) :=
    (s.mirrorWidth.le_relabel_fly g').mp le_rfl
  apply ((vg.mul s.mirrorWidth v₀).mul s.mirrorWidth vg').congr
  exact Eventually.of_forall fun i ↦ by rw [comm, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private lemma project (f : J → I) :
    LimitState.Map (fun _ x ↦ x ∘ f) (arithmeticTateProfile q w d) (arithmeticTateProfile q (w ∘ f) (d ∘ f)) := by
  have v : MapsByApproximateAction (fun _ ↦ (1 : Matrix I I (R L _)).submatrix id f)
      (arithmeticTateProfile q (w ∘ f) (d ∘ f)) (arithmeticTateProfile q w d) := by
    refine (arithmeticTateProfile_mapsByApproximateAction q hw hd (fun _ ↦ hw _) (fun _ ↦ hd _)
      ((1 : Matrix I I ℤ).submatrix id f) ?_).congr ?_
    · simp +contextual [Matrix.one_apply]
    · refine Eventually.of_forall fun _ ↦ ?_
      ext i j
      simp [Matrix.one_apply]
  have hf : s.batch.QuasiAdditive (fun i (x : s.wordsBase I (s.f.n i)) ↦ x ∘ f) :=
    .of_additive fun _ _ _ ↦ rfl
  exact v.map.of_near (hf.map_near (s.mirrorWidth.approximateAction_one L I))

end

variable [Recenter.Laws] (b : MeasurementData s) (q : CyclotomicMarking s L) {w d : I → ℕ}
variable (hw : ∀ i, w i ≤ s.N) (hd : ∀ i, d i ≤ w i)
include hw hd

private lemma split (e : J ⊕ H ≃ I) :
    b.AllRecordingsAdmissible (s.wordsBase I) (arithmeticTateProfile q w d) ↔
      b.AllRecordingsAdmissible (s.wordsBase J) (arithmeticTateProfile q (w ∘ e ∘ Sum.inl) (d ∘ e ∘ Sum.inl)) ∧
      b.AllRecordingsAdmissible (s.wordsBase H) (arithmeticTateProfile q (w ∘ e ∘ Sum.inr) (d ∘ e ∘ Sum.inr)) := by
  let f := e ∘ Sum.inl
  let g := e ∘ Sum.inr
  have hwL : ∀ i, (w ∘ f) i ≤ s.N := fun _ ↦ hw _
  have hwR : ∀ i, (w ∘ g) i ≤ s.N := fun _ ↦ hw _
  have hdL : ∀ i, (d ∘ f) i ≤ (w ∘ f) i := fun _ ↦ hd _
  have hdR : ∀ i, (d ∘ g) i ≤ (w ∘ g) i := fun _ ↦ hd _
  let c (n : ℕ) : s.wordsBase I n ≃ s.wordsBase J n × s.wordsBase H n :=
    ((ComplexDigits.reindex _ e.symm).trans (ComplexDigits.binary ..)).toEquiv
  have hc : s.batch.QuasiAdditiveEquiv (fun i ↦ c (s.f.n i)) := .addEquiv _
  have h : LimitState.relabel (fun i ↦ c (s.f.n i)) (arithmeticTateProfile q w d) =
      LimitState.pack (arithmeticTateProfile q (w ∘ f) (d ∘ f)) (arithmeticTateProfile q (w ∘ g) (d ∘ g)) := by
    refine LimitState.relabel_eq_of_length hc
      (LimitState.map_to_pack.mpr ⟨project q hw hd f, project q hw hd g⟩) ?_
    rw [arithmeticTateProfile_length q hw hd, LimitState.length_pack, arithmeticTateProfile_length q hwL hdL, arithmeticTateProfile_length q hwR hdR,
      ← Fintype.card_congr e, ← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.card_sum,
      Nat.cast_add, mul_add (s.R : ℝ), add_add_add_comm, mul_add, map_add]
    exact le_rfl
  rw [← b.allRecordingsAdmissible_relabel _ _ (arithmeticTateProfile_band q hw hd) c hc, h]
  exact b.allRecordingsAdmissible_pack _ _ (arithmeticTateProfile_band q hwL hdL) (arithmeticTateProfile_band q hwR hdR)

private lemma splitGrade (i : I) :
    b.AllRecordingsAdmissible (s.wordsBase I) (arithmeticTateProfile q w d) ↔
      b.AllRecordingsAdmissible (s.wordsBase Unit) (arithmeticTateProfile q (fun _ ↦ w i) (fun _ ↦ d i)) ∧
      b.AllRecordingsAdmissible (s.wordsBase {k // k ≠ i}) (arithmeticTateProfile q (w ∘ Subtype.val) (d ∘ Subtype.val)) :=
  let e : Unit ≃ {k // k = i} :=
    ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ (), fun _ ↦ rfl, fun k ↦ Subtype.ext k.2.symm⟩
  split b q hw hd ((e.sumCongr (.refl _)).trans (Equiv.sumCompl (· = i)))

private lemma empty [IsEmpty I] : b.AllRecordingsAdmissible (s.wordsBase I) (arithmeticTateProfile q w d) := by
  have e : LimitState.anchor s.batch _ 0 = arithmeticTateProfile q w d :=
    LimitState.eq_of_length_le (arithmeticTateProfile_band q hw hd).lower (by simp [arithmeticTateProfile_length q hw hd])
  exact e ▸ b.allRecordingsAdmissible_cold _ (s.sized_words I)

variable [TateChainInitialization]

omit hw hd in
private lemma single {W D : ℕ} (hW : W ≤ s.N) (hD : D ≤ W) :
    b.AllRecordingsAdmissible (s.wordsBase Unit) (arithmeticTateProfile q (fun _ ↦ W) (fun _ ↦ D)) := by
  let m := W - D
  have he : m + D = W := Nat.sub_add_cancel hD
  have h := TateChainInitialization.start b q m D (by rwa [he])
  rw [splitGrade b q _ _ (Fin.last D)] at h
  · rw [← he]
    exact h.1
  · intro i; omega
  · exact fun _ ↦ Nat.le_add_left ..

private lemma classified : b.AllRecordingsAdmissible (s.wordsBase I) (arithmeticTateProfile q w d) := by
  induction h : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I
    · exact empty b q hw hd
    · rename_i ne
      obtain ⟨i⟩ := ne
      refine (splitGrade b q hw hd i).mpr ⟨single b q (hw i) (hd i), ?_⟩
      have hn : Fintype.card {k // k ≠ i} < n := by
        rw [← h]
        exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      exact ih _ hn (fun _ ↦ hw _) (fun _ ↦ hd _) rfl

end

public theorem SplitTateInitialization.of_chain [HasMatrixPermutationModels] [TateChainInitialization] : SplitTateInitialization where
  start b _ _ q _ _ _ _ _ hw hd := classified b q hw hd

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison
