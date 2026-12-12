module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.CabledPairs
public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.RaisingOperators
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Arithmetic realization of shears

Grade-raising involutions give a basis of vectors with prescribed leading coordinates.
Combining the corresponding coupled permutations realizes a shear that satisfies
the recovery criterion. Its arithmetic approximation has arbitrarily small
displacement on the pair of recorded states.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Chain

open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.NumberTheory.Transcendence.Schanuel.Calibration MatrixModels Pairing Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {d L : ℕ}

section Words

lemma exists_matrix {A : Type} [CommRing A] (v : I d → I d → A)
    (h : ∀ k, HasLeadingUnitAt k (v k)) :
    ∃ g : GL (I d) A, ∀ k, g.val.col k = v k := by
  let M := (Matrix.of v).transpose
  have t : M.BlockTriangular id := fun _ k hk ↦ (h k).2 _ hk
  have u : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular t]
    exact IsUnit.prod_iff.mpr fun k _ ↦ (h k).1
  exact ⟨u.unit, fun _ ↦ rfl⟩

variable [Fact L.Prime] [HasMatrixPermutationModels] {b : ℕ}

lemma shear (T : Type) [Finite T] (v : I d → Wire L b (I d))
    (h : ∀ k, HasLeadingUnitAt k (v k)) :
    Function.Bijective (fun z ↦
      (z.1, (liftPair T (charge L (∑ k, pay k (v k))) z).1)) := by
  obtain ⟨g,hg⟩ := exists_matrix v h
  apply Finite.injective_iff_bijective.mp
  rintro ⟨x,y⟩ ⟨u,w⟩ h
  obtain rfl : x = u := congrArg Prod.fst h
  refine Prod.ext rfl (funext fun t ↦ ?_)
  have e : (charge L (∑ k, pay k (v k)) (x t, y t)).1 =
      (charge L (∑ k, pay k (v k)) (x t, w t)).1 := congrFun (congrArg Prod.snd h) t
  simpa [charge_apply, Finset.sum_apply, ← hg, total_pay_col] using e

def internal : GL (I d) (R L b) →* Equiv.Perm (ComplexDigits b (I d) × ComplexDigits b (I d)) :=
  (MonoidHom.mk' (Equiv.prodCongr (Equiv.refl _)) (fun _ _ ↦ rfl)).comp fly

lemma sandwich (g : GL (I d) (R L b)) (hs : g * g = 1)
    (j : I d) (v : Wire L b (I d)) :
    internal g * cable j v * internal g = cable j (g.val *ᵥ v) := by
  have c : internal g * cable j v = cable j (g.val *ᵥ v) * internal g :=
    fly_cable j v g
  rw [c, mul_assoc, ← map_mul, hs, map_one, mul_one]

end Words

/-! ## Reachability -/

section

variable {ι : Type} {b : ι → ℕ}

/-- Allowed pair permutations with displacement tolerance. -/
abbrev Allows (b : ι → ℕ) (d : ℕ) :=
  ℝ → (∀ i, Equiv.Perm (ComplexDigits (b i) (I d) × ComplexDigits (b i) (I d))) → Prop

/-- Reachability rules to make an blockDilation. -/
structure PermutationReachability (L : ℕ) (u : Filter ι) (ε : ℝ) (A : Allows b d) : Prop where
  congr : ∀ {a P Q}, A a P → (∀ᶠ i in u, P i = Q i) → A a Q
  weaken : ∀ {a b P}, A a P → a ≤ b → A b P
  one : A 0 (fun _ ↦ 1)
  mul : ∀ {a b P Q}, A a P → A b Q → A (a+b) (fun i ↦ P i * Q i)
  basic (k : I d) : A ε (fun _ ↦ cable (L := L) k (Pi.single 0 1))
  spark (j : Fin d) :
    ∃ g : ∀ i, GL (I d) (R L (b i)),
      A ε (fun i ↦ internal (g i)) ∧
      ∀ᶠ i in u, g i * g i = 1 ∧
        ∀ v, HasLeadingUnitAt j.castSucc v → HasLeadingUnitAt j.succ ((g i).val *ᵥ v)

namespace PermutationReachability
variable [Fact L.Prime] [HasMatrixPermutationModels] {u : Filter ι} {ε : ℝ} {A : Allows b d}

lemma reach (f : PermutationReachability L u ε A) (k n : I d) :
    ∃ v : ∀ i, Wire L (b i) (I d),
      A ((2 * (n.val : ℝ) + 1) * ε) (fun i ↦ cable k (v i)) ∧
      ∀ᶠ i in u, HasLeadingUnitAt n (v i) := by
  induction n using Fin.induction with
  | zero =>
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]
    refine ⟨_, f.basic k, Eventually.of_forall fun _ ↦ ⟨by simp, fun j hj ↦ ?_⟩⟩
    rw [Pi.single_eq_of_ne (ne_of_gt hj)]
  | succ j ih =>
    obtain ⟨v,hv,lv⟩ := ih
    obtain ⟨g,hg,lg⟩ := f.spark j
    refine ⟨fun i ↦ (g i).val *ᵥ v i, ?_, ?_⟩
    · rw [Fin.val_succ, Nat.cast_add, Nat.cast_one,
        show (2 * ((j.val:ℝ)+1) + 1) * ε = ε + (2*j.val+1)*ε + ε by ring]
      apply f.congr (f.mul (f.mul hg hv) hg)
      exact lg.mono fun _ hi ↦ sandwich _ hi.1 ..
    · exact (lg.and lv).mono fun _ hi ↦ hi.1.2 _ hi.2

omit [Fact L.Prime] [HasMatrixPermutationModels] in
lemma combine (f : PermutationReachability L u ε A)
    (v : ∀ _ : I d, ∀ i, Wire L (b i) (I d))
    {c : ℝ} (h : ∀ k, A c (fun i ↦ cable k (v k i))) (s : Finset (I d)) :
    A (s.card * c) (fun i ↦ charge L (∑ k ∈ s, pay k (v k i))) := by
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty, charge_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
      using f.one
  | @insert k s hs ih =>
    simp only [Finset.sum_insert hs, Finset.card_insert_of_notMem hs, Nat.cast_add, Nat.cast_one,
      charge_add]
    rw [add_mul, one_mul, add_comm]
    exact f.mul (h k) ih

lemma signal (f : PermutationReachability L u ε A) (hε : 0 ≤ ε)
    {η : ℝ} (hη : (d+1) * ((2*d+1) * ε) ≤ η) :
    ∃ P, A η P ∧ ∀ᶠ i in u, ∀ (T : Type) [Finite T],
      Function.Bijective (fun z ↦ (z.1, (liftPair T (P i) z).1)) := by
  choose v hv lv using fun k ↦ f.reach k k
  have h (k) : A ((2*d+1) * ε) (fun i ↦ cable k (v k i)) := by
    apply f.weaken (hv k)
    have : k.val ≤ d := Nat.le_of_lt_succ k.isLt
    gcongr
  refine ⟨_, f.weaken (f.combine v h Finset.univ) (by simpa [I] using hη), ?_⟩
  exact (eventually_all.mpr lv).mono fun _ hi T _ ↦ shear T _ hi

end PermutationReachability
end

/-! ## Arithmetic -/

open Presentation Circuit

lemma ideal {ι : Type} {w : ThermalScale ι} {M X : ThermalReg w}
    (p : ∀ i, Equiv.Perm (X i × X i)) {g : M ◇ X ◇ X ⇝ M ◇ X ◇ X}
    (hp : ∀ i, Function.Bijective (fun z ↦ (z.1, (p i z).1)))
    (h : PathCalibration.ExpClose w g.mat (fun i ↦ ((Equiv.refl _).prodCongr (p i)).pmat ℂ)) :
    Swap.Ideal M X g := by
  simp only [Equiv.pmat_prodCongr, Equiv.pmat_refl] at h
  obtain ⟨c,hc,e⟩ := h.exp
  exact ⟨c,hc,e.mono fun i hi ↦ ⟨_, hp i, hi⟩⟩

section

variable {p : Plan} {f : SelectedScales p} {E : StateFamily f} {w : Waist p} {M X Y : Rack} {ε δ : ℝ}

def HasStabilizedApproximation (w : Waist p) (M : Rack) (x : Family f E X) (a : ℝ) (P : PermutationFamily f X) : Prop :=
  HasApproximatePermutation w ((Family.cold _ _ M).pack x) a
    (fun i c ↦ (Equiv.refl _).prodCongr (P i c))

namespace HasStabilizedApproximation
variable {x : Family f E X} {P Q : PermutationFamily f X}

lemma congr (h : HasStabilizedApproximation w M x ε P) (eq : ∀ᶠ i in f.V, ∀ c, P i c = Q i c) :
    HasStabilizedApproximation w M x ε Q :=
  HasApproximatePermutation.congr h (eq.mono fun _ hi _ ↦ by rw [hi])

lemma weaken (h : HasStabilizedApproximation w M x ε P) (le : ε ≤ δ) : HasStabilizedApproximation w M x δ P :=
  HasApproximatePermutation.weaken h le

lemma one : HasStabilizedApproximation w M x 0 (fun _ _ ↦ 1) := HasApproximatePermutation.one

lemma mul (h : HasStabilizedApproximation w M x ε P) (k : HasStabilizedApproximation w M x δ Q) :
    HasStabilizedApproximation w M x (ε+δ) (fun i c ↦ P i c * Q i c) := by
  unfold HasStabilizedApproximation at *
  have hh := HasApproximatePermutation.mul h k
  exact hh

lemma intro (h : HasApproximatePermutation w x ε P) : HasStabilizedApproximation w M x ε P :=
  h.watch _

lemma insert (h : HasStabilizedApproximation w M x ε P) (y : Family f E Y) :
    HasStabilizedApproximation w M (y.pack x) ε (fun i c ↦ (Equiv.refl _).prodCongr (P i c)) :=
  HasApproximatePermutation.insert h y

lemma admissiblePair [Swap.RecoveryCriterion] [∀ i s, (E i s).Buffered] (H : ClosedPairs f w E)
    (L : Swap.Lamp X) (hv : L.Valid p)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ s θ,
      dist (x i s θ) (StateLimit.cold (E i s) _) ^ 2 ≤
        dist (L.on p (f.n i) (E i s)) (StateLimit.cold (E i s) _) ^ 2 + ε)
    (h : ∀ η : ℝ, 0 < η → ∃ M P, p.Sized M ∧ HasStabilizedApproximation w M ((L.family f E).pack x) η P ∧
      ∀ᶠ i in f.V, ∀ c, Function.Bijective (fun z ↦ (z.1, (P i c z).1))) :
    H.admissiblePair X x := by
  refine Swap.CanSwap.admissiblePair ⟨hv, hl, fun η hη ↦ ?_⟩ H
  obtain ⟨M,P,size,⟨d,dg,cg,tg⟩,swap⟩ := h η hη
  refine ⟨M,d,size,dg,?_⟩
  filter_upwards [cg,tg,swap] with i cg tg swap s θ
  exact ⟨ideal (P i) swap (tg s θ),cg s θ⟩

end HasStabilizedApproximation
end

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p} {s : MeasurementStage j}

/-- Controlled arithmetic approximations to grade-raising involutions. -/
def HasRaisingSteps (b : MeasurementData s) (L : ℕ) (x : b.Strip (s.words (I d))) (ε : ℝ) (M : Rack) : Prop :=
  ∀ k : Fin d,
    ∃ g : ∀ i, GL (I d) (R L (s.band i)),
      HasStabilizedApproximation s.w M (b.still _ x) ε
        (fun i _ ↦ Equiv.arrowCongr (Equiv.refl _) (fly (g i))) ∧
      ∀ᶠ i in s.f.V, g i * g i = 1 ∧
        ∀ v, HasLeadingUnitAt k.castSucc v → HasLeadingUnitAt k.succ ((g i).val *ᵥ v)

abbrev Ready (b : MeasurementData s) (m : ℕ) (x : b.Strip (s.words (I d))) (M : Rack) :
    Allows s.band d :=
  fun a P ↦ HasStabilizedApproximation s.w M
    ((b.still _ (lampStrip b m d)).pack (b.still _ x)) a
    (fun i c ↦ liftPair (Site c) (P i))

variable [HasMatrixPermutationModels] [DigitScale.Facts] [Fact L.Prime] [Recenter.Laws]
variable {q : CyclotomicMarking s L} {b : MeasurementData s} {m : ℕ}
variable (bound : m+d ≤ s.N) {x : b.Strip (s.words (I d))}
variable (hx : b.Records (s.wordsBase _) (mainSeed q m d) x)
include bound hx

lemma exists_sequence {ε : ℝ} (he : 0 < ε) {M : Rack} (h : HasRaisingSteps b L x ε M) :
    PermutationReachability L s.f.V ε (Ready b m x M) := by
  unfold Ready
  constructor
  · exact fun h eq ↦ HasStabilizedApproximation.congr h (eq.mono fun _ hi _ ↦ by rw [hi])
  · exact fun h ↦ HasStabilizedApproximation.weaken h
  · simp only [map_one]; exact HasStabilizedApproximation.one
  · intro _ _ _ _ h k
    simp only [map_mul]
    exact HasStabilizedApproximation.mul h k
  · exact fun k ↦ HasStabilizedApproximation.intro (driven_cable bound hx he k)
  · intro j
    obtain ⟨g,hg,lg⟩ := h j
    exact ⟨g, hg.insert (b.still _ (lampStrip b m d)), lg⟩

lemma admissiblePair_of_raisingOperators [Swap.RecoveryCriterion]
    (h : ∀ ε : ℝ, 0 < ε → ∃ M, j.plan.Sized M ∧ HasRaisingSteps b L x ε M) :
    b.H.admissiblePair _ (b.still _ x) := by
  refine HasStabilizedApproximation.admissiblePair b.H (lamp s m d) (valid ..)
    (fun _ he ↦ (length_estimate bound hx he).mono fun _ hi _ _ ↦ hi) ?_
  intro η hη
  let ε : ℝ := η / ((d+1) * (2*d+1))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨M, size, spar⟩ := h ε he
  have near : (d+1) * ((2*d+1) * ε) ≤ η := by
    rw [← mul_assoc, mul_div_cancel₀ η (by positivity)]
  obtain ⟨P,ready,swap⟩ := (exists_sequence bound hx he spar).signal he.le near
  exact ⟨M,fun i c ↦ liftPair (Site c) (P i),size,ready,
    swap.mono fun _ hi c ↦ hi (Site c)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Chain
