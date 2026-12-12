module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.WeightDecomposition
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.ApproximatePermutations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.PaymentPermutations
public import OAI.NumberTheory.Transcendence.Schanuel.Swap.Comparison
import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MeasurementScales

/-!
# Coupled permutations on pairs of registers

The cable permutation couples a state to a reference register. When the two states have the
recordings used here, this permutation has an arithmetic approximation of arbitrarily
small displacement.

The construction uses the pairing and transport arguments from
`Schanuel.PathProfiles`, `Schanuel.PathTransport`, and `Schanuel.Swap`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Chain

open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration MatrixModels Presentation Circuit Matrix OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet Topology

/-- Repeat a pair permutation over a word, retaining external-main grouping. -/
def liftPair (T : Type) {X : Type} :
    Equiv.Perm (X × X) →* Equiv.Perm ((T → X) × (T → X)) :=
  let e := Equiv.arrowProdEquivProdArrow T (fun _ ↦ X) (fun _ ↦ X)
  MonoidHom.mk' (fun g ↦
    e.symm.trans ((Equiv.arrowCongr (Equiv.refl _) g).trans e)) (fun _ _ ↦ rfl)

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p} {s : MeasurementStage j}
variable [Recenter.Laws]

section Pair
open MeasurementData
variable (X : ℕ → Type)
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
variable {b : MeasurementData s} {ε : ℝ}

lemma driven_single (hε : 0 < ε) {x} {t} (ht : b.Records X x t)
    (e : ∀ n, Equiv.Perm (X n))
    (qe : s.batch.QuasiAdditiveEquiv (fun i ↦ e (s.f.n i)))
    (hf : x.relabel (fun i ↦ e (s.f.n i)) = x) :
    Pairing.HasApproximatePermutation s.w (b.still _ t) ε
      (fun i _ ↦ Equiv.arrowCongr (Equiv.refl _) (e (s.f.n i))) := by
  refine Pairing.HasApproximatePermutation.perm (X := bandRack X) (fun n _ ↦ Equiv.arrowCongr (Equiv.refl _) (e n)) ?_
  have he := ht.relabel X qe
  rw [hf] at he
  exact ((he.close ht).eventually (ge_mem_nhds hε)).mono fun _ hi _ _ ↦ hi

lemma driven_pair (hε : 0 < ε) {x y} {t u} (ht : b.Records X x t) (hu : b.Records X y u)
    (e : ∀ n, Equiv.Perm (X n × X n))
    (qe : s.batch.QuasiAdditiveEquiv (fun i ↦ e (s.f.n i)))
    (hf : (x.pack y).relabel (fun i ↦ e (s.f.n i)) = x.pack y) :
    Pairing.HasApproximatePermutation s.w ((b.still _ t).pack (b.still _ u)) ε
      (fun i c ↦ liftPair (Site c) (e (s.f.n i))) := by
  let f := (b.still _ t).pack (b.still _ u)
  have h : Pairing.HasApproximatePermutation s.w (f.perm (zip X X)) ε _ :=
    driven_single _ hε (ht.pack hu) e qe hf
  have h' := h.reindex (zip X X).symm
  rw [← Pairing.Family.perm_trans,
    show (zip X X).trans (zip X X).symm = Pairing.Perm.refl _ from rfl,
    Pairing.Family.perm_refl] at h'
  exact h'

end Pair

abbrev I (d : ℕ) := Fin (d+1)

variable (s) {L : ℕ}

abbrev cut (m : ℕ) (n : ℕ) : ℕ :=
  WeightCut.radius (s.R - m) (j.plan.K n)

abbrev lamp (m d : ℕ) : Swap.Lamp (s.words (I d)) :=
  Swap.busLamp j.plan s.bits (cut s m) (I d)

omit [Recenter.Laws] in
lemma valid (m d : ℕ) : (lamp s m d).Valid j.plan :=
  Swap.busLamp_valid _ _ _ _ (s.sized_words _)

variable {s} (q : CyclotomicMarking s L)

abbrev lampStrip (b : MeasurementData s) (m d : ℕ) : b.Strip (s.words (I d)) :=
  fun i ↦ (lamp s m d).on _ _ (b.engine i)

abbrev external (m d : ℕ) :=
  arithmeticTateProfile q (fun _ : I d ↦ m) (fun _ ↦ 0)

abbrev mainSeed (m d : ℕ) :=
  arithmeticTateProfile q (fun i : I d ↦ m + i.val) Fin.val

variable {m d : ℕ} (bound : m+d ≤ s.N)
include bound

omit [Recenter.Laws] in
lemma external_step :
    external q m d = Register.step s.batch s.band (I d) (cut s m ∘ s.f.n) := by
  have ht (i) : markingChange q (fun _ : I d ↦ 0) i = 1 := by
    apply Units.ext
    simp [markingChange, MovingFlags.beam_val]
  simp only [external, arithmeticTateProfile, ht, map_one]
  refine (LimitState.relabel_refl _).trans ?_
  exact s.fits.peak_eq _ s.m (by omega)

variable [DigitScale.Facts]

lemma taped_lamp (b : MeasurementData s) :
    b.Records (s.wordsBase _) (external q m d) (lampStrip b m d) := by
  rw [external_step q bound]
  obtain ⟨x,h,c⟩ :=
    (Register.band_step s.fits.mantle s.band (I d) (cut s m ∘ s.f.n)).exists_rep
  exact ⟨x,c,h,Swap.busLamp_record s.f b.T s.bits (cut s m) (I d) c h⟩

variable [HasMatrixPermutationModels] [Fact L.Prime]
variable {q} {b : MeasurementData s} {x : b.Strip (s.words (I d))}
variable (hx : b.Records (s.wordsBase _) (mainSeed q m d) x)
include hx

lemma length_estimate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.f.V, dist (x i) (StateLimit.cold (b.engine i) _) ^ 2 ≤
      dist (lampStrip b m d i) (StateLimit.cold _ _) ^ 2 + ε := by
  have hm := arithmeticTateProfile_length q (wt := fun i : I d ↦ m + i.val) (degree := Fin.val)
    (fun i ↦ by omega) (fun i ↦ by omega)
  have hl := arithmeticTateProfile_length q (wt := fun _ : I d ↦ m) (degree := fun _ ↦ 0)
    (fun i ↦ by omega) (fun i ↦ by omega)
  simp only [Nat.cast_zero, Nat.cast_add, sub_zero, add_sub_cancel_right] at hm hl
  refine hx.length hm ?_ hε
  rw [← external, external_step q bound, Register.length_step s.fits.mantle] at hl
  apply (s.batch.eval_tendsto_iff.mp hl).congr
  intro i
  rw [lampStrip, lamp, (eq_div_iff (j.plan.log_K_pos _).ne').mpr (Swap.busLamp_dist_sq ..),
    div_eq_inv_mul]
  rfl

lemma driven_cable {ε : ℝ} (hε : 0 < ε) (k : I d) :
    Pairing.HasApproximatePermutation s.w ((b.still _ (lampStrip b m d)).pack (b.still _ x)) ε
      (fun _ c ↦ liftPair (Site c) (cable (L := L) k (Pi.single 0 1))) := by
  refine driven_pair _ hε (taped_lamp q bound b) hx (fun _ ↦ cable k (Pi.single 0 1))
    (s.mirrorWidth.qiso_cable ..) (s.mirrorWidth.relabel_cable _ _ ?_)
  let A := vecMulVec (Pi.single 0 1 : I d → ℤ) (Pi.single k 1)
  refine (arithmeticTateProfile_mapsByApproximateAction q (fun i ↦ by omega) (fun i ↦ by omega)
    (fun i ↦ by omega) (fun i ↦ by omega) A ?_).congr ?_
  · simp [A, vecMulVec, Pi.single_apply]
  · refine Eventually.of_forall fun _ ↦ ?_
    ext i j
    simp [A, vecMulVec, Pi.single_apply]

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Chain
