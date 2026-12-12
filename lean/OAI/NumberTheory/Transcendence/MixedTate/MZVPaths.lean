module

public import OAI.NumberTheory.Transcendence.MixedTate.MZVOver
public import OAI.NumberTheory.Transcendence.Curves.Cobar.ArchSpec
public import OAI.NumberTheory.Transcendence.Curves.Integrals.LiStep
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZPath
public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric
public import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
public import OAI.NumberTheory.Transcendence.MixedTate.OverOne

/-!
# MZVs via paths

Using tangential paths as a family of triangular period matrices for the
multiple-zeta-value theorem over F₁. Also conjugacy consequences and MZVs
in the period ring.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups MumfordTate Curves Hoffman

namespace Paths

variable [FreeLine]

theorem liMatrix_match (hp : PathConjugates) (σ : GalC) (n) :
    HConjugate σ (liMatrix 1 n).toSys (liMatrix 1 n).toSys :=
  OrdinaryPairs.liMatrix (K:=qbar) (@hp σ) (TMatrix.correspondence_matches HConjugateBase.closed σ)
    (ξ := 1) (η := 1) (map_one σ) qbar.one_mem n

theorem pathLi_match (hp : PathConjugates) {σ : GalC} {ξ η : ℂˣ}
    (he : σ ξ = η) (hq : ξ.val ∈ qbar) (ho : IsOfFinOrder ξ) (d) :
    HConjugate σ (TMatrix.step d (pathLi d ξ)).toSys (TMatrix.step d (pathLi d η)).toSys :=
  OrdinaryPairs.pathLi (K:=qbar) (@hp σ) (TMatrix.correspondence_matches HConjugateBase.closed σ) he hq ho d

theorem associator_mem (R : Subalgebra qbar ℂ)
    (h : ∀ n i j, (liMatrix 1 n).P i j ∈ R) (w : List Bool) :
    associator w ∈ R := by
  obtain ⟨c,hc⟩ := (TMatrix.mem_bet_iff_sum ..).mp (liMatrix_straight .one w.length)
  have e := congrFun hc ⟨w,le_rfl⟩
  rw [Finset.sum_apply] at e
  change _ = associator w at e
  rw [← e]
  exact sum_mem fun i _ => (R.toSubmodule.restrictScalars ℚ).smul_mem _ (h _ _ _)

theorem mzv_mem (hr : Hoffman.Realization) (R : Subalgebra qbar ℂ)
    (h : ∀ n i j, (liMatrix 1 n).P i j ∈ R) (s : List ℕ) (hs : Admissible s) :
    (mzv s : ℂ) ∈ R := by
  have hm := associator_mem R h (code s)
  rw [hr _ associator_kz s hs] at hm
  have hu := R.mul_mem (pow_mem (neg_mem R.one_mem) s.length) hm
  rwa [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hu

theorem mzvField_le (hr : Hoffman.Realization) (F : IntermediateField qbar ℂ)
    (h : ∀ n, matrixField qbar (liMatrix 1 n).P ≤ F) : mzvField ≤ F :=
  mzvField_le_iff.mpr (mzv_mem hr F.toSubalgebra (fun n => matrixField_le_iff.mp (h n)))

end Paths

theorem MZVOverOne.assemblyStep [FreeLine] [OneKummerTheory]
    [GeometricGeneric] (hs : ShortF1) (hp : PathConjugates)
    (hr : Hoffman.Realization) (hb : HoffmanBasis) (hg : FreeGenerators) : MZVOverOne := by
  let P : TMatrix.Family := fun _ _ _ p =>
    HGeometric p.toSys ∧ ∀ i j, p.deg i - p.deg j = 1 → p.unip i j ∈ MZVOver.piField
  have ht : tatePeriod ∈ F1 := logField_le_F1 (mem_logField two_pi_I_mem_logSpace)
  refine MZVOver.of_paths (P := P) hb hg geometric_generic hs ht
    (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => h.2) ?_
  intro K _ h
  refine Paths.mzvField_le hr _ (fun n => h ⟨(Paths.liMatrix_match hp 1 n).fst,
    fun i j hd => ?_⟩)
  obtain ⟨q,hq⟩ := liMatrix_adjacent n i j hd
  rw [← hq, eq_ratCast]
  exact SubfieldClass.ratCast_mem _ _

end OAI.NumberTheory.Transcendence.MixedTate
