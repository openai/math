module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds.Statement
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Quasilinearization
import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductSquares

/-!
# A midpoint estimate for chains of submodule joins

Construct a common midpoint that realizes successive joins and their meets. Polarization
of squared distances recovers the mixed length inequality from the comparison bound.
-/

noncomputable section
open OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Growth

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds

open OAI.NumberTheory.Transcendence.Schanuel OAI.Analysis LimitState MatrixModels ModelComparison
open scoped Alphabet

section

variable [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {job : CalibrationProblem p}
variable {s : MeasurementStage job} {L : ℕ} {I : Type} [Fintype I]

lemma radixScale (s : MeasurementStage job) : CompatibleRadixScale s.batch.toScale s.band :=
  ⟨s.weight_tendsto, _, s.width_tendsto⟩

local notation "H" => algebraMap ℝ (RealGerm s.batch.U)
local notation "X" => (fun i ↦ ComplexDigits (s.band i) I)
local notation "hot" => anchor s.batch X
local notation "M" => s.batch.mass X

abbrev vol (U : Seat s L I) := volumeHt s.batch.toScale U.pull

/-! ## Squared-distance estimates -/

lemma sq_le_mass {y : Scene s I} (hy : y.Band 0 1) :
    (hot 0).sq y ≤ M := by
  refine (sq_mono hy.lower hy.upper).trans_eq ?_
  rw [sq_anchor, map_zero, map_one]
  ring

section
variable [Fact L.Prime] [HasSubmoduleCharts]

lemma length_read_eq_mul (U : Seat s L I) (t : ℝ) :
    (U.read t).length = H t * vol U :=
  (radixScale s).length_reading ..

lemma sq_read_eq_sq_mul (U : Seat s L I) (t : ℝ) :
    (hot 0).sq (U.read t) = H t ^ 2 * vol U := by
  rw [← (radixScale s).reading_zero U.pull, Seat.read, reading_eq, reading_eq,
    sq_relabel ((radixScale s).qiso_chart U.pull), sq_pack, sq_self, sq_anchor,
    (radixScale s).mass_hot, map_zero]
  unfold vol
  ring

/-- The squared distance to an expanding submodule reading has quadratic
term given by its volume and linear term given by its overlap with the scene.
The error is bounded by the mass of the unit band. -/
lemma sq_read_bounds {y : Scene s I} (hy : y.Band 0 1) (U : Seat s L I) {t : ℝ} (ht : 1 ≤ t) :
    H t ^ 2 * vol U - 2 * H t * H (U.score y) ≤ y.sq (U.read t) ∧
    y.sq (U.read t) ≤ H t ^ 2 * vol U - 2 * H t * H (U.score y) + M := by
  let z := y ⊓ U.read t
  have len : H (U.score y) = z.length := by
    rw [Seat.score, (radixScale s).real_valAt, ← (radixScale s).reading_cap U.pull zero_le_one ht,
      inf_comm _ (hot 1), ← inf_assoc, inf_eq_left.mpr hy.upper]
  have b : (U.read t).Band 0 t := (radixScale s).reading_band U.pull (zero_le_one.trans ht)
  have top : U.read t ≤ (hot 0).shift t := by
    rw [shift_anchor, zero_add]
    exact b.upper
  have lo : hot 0 ≤ z := le_inf hy.lower b.lower
  have hi : z ≤ U.read t := inf_le_right
  rw [len, sq_via_inf]
  constructor
  · have h := bracket_le_of_shift lo top
    rw [bracket, sq_self, sq_read_eq_sq_mul, D_of_le lo, length_anchor, map_zero] at h
    linear_combination 2 * h + sq_ge_zero z y + sq_ge_zero z (hot 0)
  · have h := bracket_le_of_shift hi top
    rw [bracket, sq_comm _ (hot 0), sq_read_eq_sq_mul, sq_comm z (hot 0), sq_self,
      D_of_le hi, length_read_eq_mul] at h
    linear_combination 2 * h + (sq_via lo inf_le_left).trans (sq_le_mass hy)

/-- Lower bound the contribution of one slot to the four-point inequality. -/
lemma fourPointContribution_lower_bound {y z : Scene s I} (hy : y.Band 0 1) (hz : z.Band 0 1)
    {U V V' : Seat s L I} (v : vol V = vol V') {t : ℝ} (ht : 1 ≤ t) (f : ℝ) :
    4 * H t ^ 2 * (vol V - vol U) + 4 * H t * (H (U.score z) - H (V'.score y)) - 2 * M ≤
      2 * y.sq ((V'.read t).shift f) +
        2 * ((V.read t).shift f).sq (hot (2*f)) -
        y.sq (hot (2*f)) - z.sq (U.read (2*t)) := by
  have hU := (sq_read_bounds hz U (show 1 ≤ 2*t by linarith only [ht])).2
  rw [map_mul, map_ofNat] at hU
  rw [sq_comm y, sq_shift, sq_comm _ y, show hot (2*f) = ((hot 0).shift f).shift f by
      rw [shift_anchor, shift_anchor, zero_add, two_mul],
    sq_shift_shift, sq_comm (V.read t), sq_shift, sq_read_eq_sq_mul,
    sq_comm y (((hot 0).shift f).shift f), sq_shift, sq_shift,
    length_read_eq_mul, length_read_eq_mul, length_shift, length_anchor, map_zero, v]
  linear_combination hU + 2 * (sq_read_bounds hy V' ht).1 + sq_le_mass hy

end

/-! ## Simultaneous midpoint -/

lemma shift_read_eq_geo [Fact L.Prime] [HasSubmoduleCharts] (U : Seat s L I) (t f : ℝ) :
    (U.read t).shift f = geo (U.read (2*t)) (hot (2*f)) CAT.halfTime := by
  have h := (radixScale s).qiso_chart U.pull
  rw [Seat.read, reading_eq, Seat.read, reading_eq, ← relabel_anchor h,
    ← pack_anchor _ _ _ (2*f), ← relabel_geo h, ← relabel_shift h,
    shift_pack, shift_anchor, shift_anchor, geo_pack, geo_anchor, geo_anchor,
    show (CAT.halfTime : ℝ) = 1/2 by rfl]
  ring_nf

variable {m : ℕ}
local notation "J" => Fin (m+1)

def addFirstCoordinate (G : Type) [AddCommGroup G] : (J → G) ≃+ (J → G) where
  toFun v j := if j = 0 then v j else v j + v 0
  invFun v j := if j = 0 then v j else v j - v 0
  left_inv _ := by funext j; by_cases h : j = 0 <;> simp [h]
  right_inv _ := by funext j; by_cases h : j = 0 <;> simp [h]
  map_add' _ _ := by funext j; simp only [Pi.add_apply]; split <;> abel

def relabelForMerge (s : MeasurementStage job) (I : Type) (m : ℕ) : Pivot s I (m+1) :=
  fun _ ↦ (addFirstCoordinate _).toEquiv

local notation "mergeRelabeling" => Pivot.pull (relabelForMerge s I m)

omit [Fintype I] in
lemma quasiAdditiveEquiv_mergeRelabeling : s.batch.QuasiAdditiveEquiv mergeRelabeling :=
  Scale.QuasiAdditiveEquiv.addEquiv («X» := fun i ↦ J → X i) (Y := fun i ↦ J → X i) (fun _ ↦ addFirstCoordinate _)

omit [Fintype I] in
lemma mergeRelabeling_symm_apply (i) (v : J → X i) (j : J) :
    (mergeRelabeling i).symm v j = if j = 0 then v j else v j - v 0 := rfl

lemma relabel_packPi_same (x : Scene s I) :
    relabel mergeRelabeling (packPi (fun _ ↦ x)) = packPi (fun _ ↦ x) := by
  refine relabel_eq_of_length quasiAdditiveEquiv_mergeRelabeling (Map.pi fun j ↦ ?_) le_rfl
  change Map (fun i (v : J → X i) ↦ if j = 0 then v j else v j + v 0) _ _
  have ev := map_eval (fun _ : J ↦ x)
  split
  · exact ev j
  · exact (ev j).add (ev 0)

/-!
Relabeling adds slot zero to each other slot. The second endpoint shifts the slots
by staggered amounts, so a single midpoint realizes all joins and meets in the chain.

To identify the midpoint, map each proposed output into the midpoint and compare total
lengths. The shifts allow map_accumulatorSlot_midpoint tail vectors to be differenced, isolating a single slot
that carries the constraints from the corresponding input and all earlier inputs.
-/

section
omit [StateSpace.Facts]

def accumulatorShift (t : ℝ) (j : J) : ℝ := (m - (j.val : ℝ)) * t
def outputShift (t : ℝ) : J → ℝ := Fin.cons 0 (fun i ↦ accumulatorShift t i.castSucc)

lemma accumulatorShift_last (t : ℝ) : accumulatorShift t (Fin.last m) = 0 := by simp [accumulatorShift]
lemma accumulatorShift_step (t : ℝ) (i : Fin m) :
    accumulatorShift t i.castSucc = t + accumulatorShift t i.succ := by
  simp [accumulatorShift]
  ring

lemma antitone_accumulatorShift {t : ℝ} (ht : 0 ≤ t) : Antitone (accumulatorShift (m := m) t) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_right
    (sub_le_sub_left (Nat.cast_le.mpr h) _) ht

lemma accumulatorShift_nonneg {t : ℝ} (ht : 0 ≤ t) (j : J) : 0 ≤ accumulatorShift t j :=
  (accumulatorShift_last t).ge.trans (antitone_accumulatorShift ht (Fin.le_last _))

lemma outputShift_nonneg {t : ℝ} (ht : 0 ≤ t) (j : J) : 0 ≤ outputShift t j := by
  cases j using Fin.cases <;> simp [outputShift, accumulatorShift_nonneg ht]

lemma outputShift_le_accumulatorShift {t : ℝ} (ht : 0 ≤ t) {j k : J} (h : k = 0 ∨ j < k) :
    outputShift t k ≤ accumulatorShift t j := by
  cases k using Fin.cases with
  | zero => exact accumulatorShift_nonneg ht j
  | succ i =>
    have hj := h.resolve_left i.succ_ne_zero
    rw [outputShift, Fin.cons_succ]
    exact antitone_accumulatorShift ht (Nat.le_of_lt_succ hj)

lemma le_accumulator {α : Type} [Lattice α] {A S T : J → α} (merge : IsMergeChain A S T)
    {j k : J} (h : k ≤ j) : S k ≤ A j := by
  have mono : Monotone A := Fin.monotone_iff_le_succ.mpr fun i ↦
    le_sup_left.trans_eq (merge.2.2 i).1
  refine le_trans ?_ (mono h)
  cases k using Fin.cases with
  | zero => exact merge.1.ge
  | succ i => exact le_sup_right.trans_eq (merge.2.2 i).1

end

abbrev mergeMidpoint (S : J → Seat s L I) (t : ℝ) :=
  geo
    (relabel mergeRelabeling (packPi fun j ↦ (S j).read (2*t)))
    (packPi fun j ↦ hot (2 * outputShift t j))
    CAT.halfTime

variable [Fact L.Prime] [HasSubmoduleCharts]

lemma map_inputSlot_midpoint (S : J → Seat s L I) (t : ℝ) (j : J) (hj : j ≠ 0) :
    Map (fun _ ↦ Pi.single j) (((S j).read t).shift (outputShift t j)) (mergeMidpoint S t) := by
  rw [shift_read_eq_geo]
  apply Map.geo _ (map_single (fun j ↦ hot (2 * outputShift t j)) j)
  rw [map_to_relabel quasiAdditiveEquiv_mergeRelabeling]
  refine (map_single (fun j ↦ (S j).read (2*t)) j).congr (fun i v ↦ ?_)
  funext k
  simp [mergeRelabeling_symm_apply, hj.symm]

def tailEmbedding (j : J) (i) (v : X i) (k : J) :=
  if k = 0 ∨ j < k then v else 0

section
variable {A S T : Fin (m+1) → Seat s L I} (merge : IsMergeChain A S T) {t : ℝ} (ht : 0 ≤ t)
include merge ht

/-- Tail vectors track the accumulated join. After unpivoting,
they look only at the slots up to j (so the join covers them);
without unpivoting, they look only at the later slots and the
trunk (so their accumulatorShift covers the fees). -/
lemma map_accumulator_midpoint (j : J) :
    Map (tailEmbedding j) (((A j).read t).shift (accumulatorShift t j)) (mergeMidpoint S t) := by
  rw [shift_read_eq_geo]
  apply Map.geo
  · rw [map_to_relabel quasiAdditiveEquiv_mergeRelabeling, map_to_packPi]
    intro k
    have hk (h : k ≤ j) : Map (fun _ a ↦ a) ((A j).read (2*t)) ((S k).read (2*t)) :=
      map_of_le ((radixScale s).reading_mono (by positivity)
        (.of_forall fun _ ↦ le_accumulator merge h _))
    simp only [mergeRelabeling_symm_apply, tailEmbedding, true_or, ite_true]
    split
    · subst k
      simp only [true_or, ite_true]
      exact hk (Fin.zero_le _)
    split
    · simp
    · simp only [zero_sub]
      next hk' => exact (hk (le_of_not_gt (fun h ↦ hk' (.inr h)))).neg
  · refine Map.pi (fun k ↦ ?_)
    unfold tailEmbedding
    split
    · next h => exact map_of_le (anchor_mono (by gcongr; exact outputShift_le_accumulatorShift ht h))
    · exact Map.zero ..

/-- Differencing tails isolates a single slot. -/
lemma map_accumulatorSlot_midpoint (i : Fin m) :
    Map (fun _ ↦ Pi.single i.succ)
      (((A i.castSucc).read t).shift (outputShift t i.succ)) (mergeMidpoint S t) := by
  rw [outputShift, Fin.cons_succ]
  have band (j : J) := ((radixScale s).reading_band (A j).pull ht).shift (accumulatorShift t j)
  refine ((map_accumulator_midpoint merge ht i.castSucc).sub
    ((map_accumulator_midpoint merge ht i.succ).mono_left
      ((band i.succ).upper.trans (le_trans ?_ (band i.castSucc).lower)))).congr ?_
  · rw [accumulatorShift_step, zero_add]
  · intro n v
    funext j
    simp only [Pi.sub_apply, tailEmbedding, Pi.single_apply,
      show i.castSucc < j ↔ i.succ ≤ j from Iff.rfl]
    by_cases h : j = i.succ
    · simp [h]
    · simp only [le_iff_lt_or_eq, or_iff_left (Ne.symm h), sub_self, ite_eq_right h]

lemma map_outputSlot_midpoint (j : J) :
    Map (fun _ ↦ Pi.single j) (((T j).read t).shift (outputShift t j)) (mergeMidpoint S t) := by
  cases j using Fin.cases with
  | zero =>
    rw [← merge.2.1, outputShift, Fin.cons_zero, ← accumulatorShift_last (m := m) t]
    refine (map_accumulator_midpoint merge ht _).congr (fun n v ↦ ?_)
    funext j
    simp [tailEmbedding, Pi.single_apply, not_lt.mpr (Fin.le_last j)]
  | succ i =>
    have hr (U V : Seat s L I) : (U ⊓ V).read t = U.read t ⊓ V.read t :=
      (radixScale s).reading_inf U.pull V.pull ht
    rw [← (merge.2.2 i).2, hr, shift_inf]
    simpa only [inf_idem] using (map_accumulatorSlot_midpoint merge ht i).inf (map_inputSlot_midpoint S t _ i.succ_ne_zero)


omit ht [HasSubmoduleCharts] in
lemma sum_volume_outputs_eq : ∑ j, vol (T j) = ∑ j, vol (S j) := by
  have slot (i : Fin m) :
      vol (T i.succ) + vol (A i.succ) = vol (A i.castSucc) + vol (S i.succ) := by
    rw [← (merge.2.2 i).2, ← (merge.2.2 i).1]
    exact volumeHt_modular _ _ _
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ slot i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at eq
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ fun j ↦ vol (S j), ← merge.2.1, ← merge.1]
  linear_combination eq + Fin.sum_univ_succ (fun j ↦ vol (A j)) -
    Fin.sum_univ_castSucc (fun j ↦ vol (A j))

lemma packPi_outputs_eq_midpoint : packPi (fun j ↦ ((T j).read t).shift (outputShift t j)) = mergeMidpoint S t := by
  symm
  refine eq_of_length_le (le_packPi.mpr (map_outputSlot_midpoint merge ht)) (le_of_eq ?_)
  rw [mergeMidpoint, length_geo, length_relabel quasiAdditiveEquiv_mergeRelabeling]
  simp only [show (CAT.halfTime : ℝ) = 1/2 by rfl, map_div₀, map_one, length_packPi,
    length_shift, length_read_eq_mul, length_anchor, map_mul, map_ofNat,
    mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, sum_volume_outputs_eq merge]
  ring

end

/-! ## Applying the four-point inequality

The sum of four-point contributions is nonpositive. Each contribution has a quadratic
lower bound in the reading parameter. The quadratic terms cancel by conservation of
volume, so the bound for all large parameters controls the linear coefficient.
-/

variable {rel : Peer s L I} {x y : Scene s I}

omit [Fact L.Prime] [HasSubmoduleCharts] in
lemma sum_fourPointContributions_nonpos (bal : Balance rel x y)
    (P Q R : J → Probe s L I) (mix : J → Bool)
    (hP : ∀ j, mix j = false → (P j).matched rel)
    (hQ : ∀ j, (Q j).matched rel) (hR : ∀ j, (R j).matched rel)
    (mid : stack R = geo (relabel mergeRelabeling (stack P)) (stack Q) CAT.halfTime) :
    ∑ j, (2 * y.sq (R j).baseScene +
      2 * (R j).arcScene.sq (Q j).arcScene - y.sq (Q j).baseScene -
      (if mix j then x.sq (P j).arcScene else y.sq (P j).baseScene)) ≤ 0 := by
  have h := bal _ _ quasiAdditiveEquiv_mergeRelabeling (relabel_packPi_same x) P Q R mix hP hQ hR mid
  have eq := sq_geo_right (relabel mergeRelabeling (stack P)) (stack Q) CAT.halfTime
  rw [← mid, sq_packPi, show (CAT.halfTime : ℝ) = 1/2 by rfl, map_div₀, map_one, map_ofNat] at eq
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination 2 * h + 2 * eq

omit [Fact L.Prime] [HasSubmoduleCharts] in
lemma sum_le_of_quadratic_bound {a b : J → ℝ} {v u : J → RealGerm s.batch.U} (zero : ∑ j, v j = ∑ j, u j)
    (bound : ∀ t : ℝ, 1 ≤ t →
      ∑ j, (4 * H t ^ 2 * (v j - u j) + 4 * H t * (H (a j) - H (b j)) - 2 * M) ≤ 0) :
    ∑ j, a j ≤ ∑ j, b j := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, M = H d := (radixScale s).real_width I
  by_contra! gap
  obtain ⟨t, ht, big⟩ := exists_gt (max 1 ((∑ _j : J, 2 * d) /
    (4 * ((∑ j, a j) - (∑ j, b j))))) |>.imp fun _ ↦ max_lt_iff.mp
  apply (bound t ht.le).not_gt
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, zero, sub_self, mul_zero, zero_add,
    ← Finset.mul_sum, Finset.sum_sub_distrib, hd, sub_pos, mul_comm 4, mul_assoc]
  have lt := (div_lt_iff₀ (mul_pos (by norm_num) (sub_pos.mpr gap))).mp big
  simpa only [map_sum, map_mul, map_ofNat, map_sub] using algebraMap_strictMono (RealGerm s.batch.U) lt

lemma mixedScoreBound (bal : Balance rel x y) (hx : x.Band 0 1) (hy : y.Band 0 1)
    (vols : ∀ U V, rel U V → vol U = vol V) (bot : rel ⊥ ⊥) :
    MixedScoreBound rel x y := by
  intro k A S T S' T' mix merge hp hr
  refine sum_le_of_quadratic_bound (I := I) (sum_volume_outputs_eq merge) fun t ht ↦ ?_
  have ht0 := zero_le_one.trans ht
  have cold : (⊥ : Seat s L I).read 0 = hot 0 := (radixScale s).reading_zero _
  let P (j) : Probe s L I := ⟨S j, S' j, 2*t, 0, by positivity, le_rfl⟩
  let Q (j : Fin (k+1)) : Probe s L I :=
    ⟨⊥, ⊥, 0, 2 * outputShift t j, le_rfl, mul_nonneg (by norm_num) (outputShift_nonneg ht0 _)⟩
  let R (j) : Probe s L I := ⟨T j, T' j, t, outputShift t j, ht0, outputShift_nonneg ht0 _⟩
  refine le_trans (Finset.sum_le_sum ?_) (sum_fourPointContributions_nonpos bal P Q R mix hp (fun _ ↦ bot) hr ?_)
  · intro j _
    simp only [P, Q, R, Probe.arcScene, Probe.baseScene, cold, shift_anchor, zero_add, shift_zero]
    split
    · exact fourPointContribution_lower_bound hy hx (vols _ _ (hr j)) ht _
    · next h =>
        rw [vols _ _ (hp j (Bool.eq_false_iff.mpr h))]
        exact fourPointContribution_lower_bound hy hy (vols _ _ (hr j)) ht _
  · simp only [P, Q, R, stack, Probe.arcScene, cold, shift_anchor, zero_add, shift_zero]
    exact packPi_outputs_eq_midpoint merge ht0

end

/-- Construct the mixed score bound using one midpoint for the merge chain. -/
public theorem MergeBoundFromBalance.of_submoduleCharts [MatrixModels.HasSubmoduleCharts] : MergeBoundFromBalance := by
  unfold MergeBoundFromBalance
  intros
  exact mixedScoreBound ‹_› ‹_› ‹_› ‹_› ‹_›

end OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds
