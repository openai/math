module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.FourPointInequality

/-!
# Length bounds for chains of submodule joins

State the length comparison for repeated joins when the final submodule and successive
intersections can be transported to the common measurement. Each input may use its arc
measurement or its common measurement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds

open OAI.NumberTheory.Transcendence.Schanuel MatrixModels ModelComparison

/-- The accumulator `A` joins each new input `S`, recording the meets in `T`. -/
def IsMergeChain {α : Type*} [Lattice α] {m : ℕ} (A S T : Fin (m+1) → α) : Prop :=
  A 0 = S 0 ∧ A (Fin.last m) = T 0 ∧
    ∀ i : Fin m, A i.castSucc ⊔ S i.succ = A i.succ ∧ A i.castSucc ⊓ S i.succ = T i.succ

variable [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {job : CalibrationProblem p}
variable {s : MeasurementStage job} {L : ℕ} {I : Type} [Fintype I]
variable (rel : Peer s L I) (x y : Scene s I)

/-- The mixed scores of the inputs are bounded by the common scores of the outputs. -/
def MixedScoreBound : Prop :=
  ∀ (m : ℕ) (A S T S' T' : Fin (m+1) → Seat s L I) (mixed : Fin (m+1) → Bool),
    IsMergeChain A S T →
    (∀ j, mixed j = false → rel (S j) (S' j)) →
    (∀ j, rel (T j) (T' j)) →
    (∑ j, if mixed j then (S j).score x else (S' j).score y) ≤ ∑ j, (T' j).score y

/-- The four-point comparison implies the mixed score bound. -/
def MergeBoundFromBalance : Prop :=
  ∀ [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {job : CalibrationProblem p}
    {s : MeasurementStage job} {L : ℕ} [Fact L.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {rel : Peer s L I} {x y : Scene s I},
    Balance rel x y →
    x.Band 0 1 → y.Band 0 1 →
    (∀ P Q, rel P Q → volumeHt s.batch.toScale P.pull = volumeHt s.batch.toScale Q.pull) →
    rel ⊥ ⊥ → MixedScoreBound rel x y

/-! ### Applying the mixed score bound

A little language for using the rule by induction, abstracting away
the number of slots.
-/

/-- Admissible input (with score). -/
def AdmissibleInput (U : Seat s L I) (u : ℝ) : Prop :=
  ∃ U' : Seat s L I, ∃ mixed : Bool, (mixed = false → rel U U') ∧
    u = if mixed then U.score x else U'.score y

/-- Admissible output (with score). -/
def AdmissibleOutput (U : Seat s L I) (u : ℝ) : Prop :=
  ∃ U' : Seat s L I, rel U U' ∧ u = U'.score y

lemma admissibleInput_arc (U : Seat s L I) : AdmissibleInput rel x y U (U.score x) :=
  ⟨⊥, true, by simp, rfl⟩

/-- The net score carried by the accumulator at the end of a merge chain. -/
def MergeChainScore (R : Seat s L I) (r : ℝ) : Prop :=
  ∃ m : ℕ, ∃ A : Fin (m+1) → Seat s L I, ∃ score : Fin (m+1) → ℝ,
    AdmissibleInput rel x y (A 0) (score 0) ∧
    A (Fin.last m) = R ∧ score (Fin.last m) = r ∧
    ∀ i : Fin m, ∃ S : Seat s L I, ∃ a b : ℝ,
      AdmissibleInput rel x y S a ∧
      A i.castSucc ⊔ S = A i.succ ∧
      AdmissibleOutput rel y (A i.castSucc ⊓ S) b ∧
      score i.castSucc + (a - b) = score i.succ

variable {rel x y} {R U V W : Seat s L I} {r a b : ℝ}

lemma AdmissibleOutput.input (x : Scene s I) (h : AdmissibleOutput rel y U a) :
    AdmissibleInput rel x y U a := by
  obtain ⟨U', h, rfl⟩ := h
  exact ⟨U', false, fun _ => h, rfl⟩

lemma AdmissibleInput.start (h : AdmissibleInput rel x y R r) : MergeChainScore rel x y R r :=
  ⟨0, fun _ => R, fun _ => r, h, rfl, rfl, fun i => Fin.elim0 i⟩

lemma MergeChainScore.merge (h : MergeChainScore rel x y R r)
    (hU : AdmissibleInput rel x y U a) (hV : AdmissibleOutput rel y V b)
    (step : R ⊔ U = W ∧ R ⊓ U = V) :
    MergeChainScore rel x y W (r + (a - b)) := by
  obtain ⟨m, A, score, h0, rfl, rfl, hj⟩ := h
  refine ⟨m+1, Fin.snoc A W, Fin.snoc score (score (Fin.last m) + (a - b)), ?_, ?_, ?_, ?_⟩
  · simpa using h0
  · exact Fin.snoc_last ..
  · exact Fin.snoc_last ..
  · intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact ⟨U, a, b, hU, step.1, step.2.symm ▸ hV, rfl⟩
    | cast i =>
      simpa only [Fin.snoc_castSucc, ← Fin.castSucc_succ] using hj i

lemma MixedScoreBound.apply_scores (move : MixedScoreBound rel x y) {m : ℕ}
    {A S T : Fin (m+1) → Seat s L I} (h : IsMergeChain A S T)
    {input pay : Fin (m+1) → ℝ}
    (hi : ∀ i, AdmissibleInput rel x y (S i) (input i))
    (ho : ∀ i, AdmissibleOutput rel y (T i) (pay i)) :
    ∑ i, input i ≤ ∑ i, pay i := by
  choose S' mixed hS hIn using hi
  choose T' hT hOut using ho
  simp_rw [hIn, hOut]
  exact move _ A S T S' T' mixed h hS hT

lemma MixedScoreBound.pay (move : MixedScoreBound rel x y) (h : MergeChainScore rel x y R r)
    (hp : AdmissibleOutput rel y R b) : r ≤ b := by
  obtain ⟨m, A, score, h0, rfl, rfl, hj⟩ := h
  choose S a b' hIn hSup hOut hScore using hj
  have hmerge : IsMergeChain A (Fin.cons (A 0) S)
      (Fin.cons (A (Fin.last m)) (fun i => A i.castSucc ⊓ S i)) :=
    ⟨rfl, rfl, fun i => by rw [Fin.cons_succ, Fin.cons_succ]; exact ⟨hSup _, rfl⟩⟩
  have ht := move.apply_scores hmerge (input := Fin.cons (score 0) a) (pay := Fin.cons b b') ?_ ?_
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at ht
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hScore i)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at he
    linarith only [he, ht, Fin.sum_univ_succ score, Fin.sum_univ_castSucc score]
  · intro i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => simpa only [Fin.cons_succ] using hIn j
  · intro i
    cases i using Fin.cases with
    | zero => exact hp
    | succ j => simpa only [Fin.cons_succ] using hOut j

end OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds
