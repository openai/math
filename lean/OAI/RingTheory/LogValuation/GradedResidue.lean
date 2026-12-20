module

public import OAI.RingTheory.LogValuation.Residue
public import OAI.RingTheory.LogValuation.GradedMap

/-!
# Associated graded ring as algebra over residue field

For a log-valued field, the residue field identifies with the degree-zero part.
We therefore equip `v.AssociatedGraded` with the `v.Residue`-algebra instance.
It is compatible with the instances over trivially valued ground fields.
(Don't also use `Algebra v.Residue K` with `v.Trivial v.Residue`;
that could cause instance conflicts.)
-/

public noncomputable section

namespace OAI.RingTheory.LogValuation

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : LogValuation K Γ)

private def lift : v.ring →+* v.AssociatedGraded where
  toFun x := v.initialForm 0 x
  map_zero' := v.initialForm_zero 0
  map_one' := v.initialForm_one
  map_add' x y := v.initialForm_add x.2 y.2
  map_mul' x y := by rw [← v.initialForm_mul x.2 y.2, add_zero]; rfl

@[no_expose]
instance : Algebra v.Residue v.AssociatedGraded :=
  (v.residueLift v.lift (fun _ hx ↦ v.initialForm_eq_zero_of_lt hx)).toAlgebra

theorem algebraMap_graded_residue_of_mem (x : v.ring) :
    algebraMap v.Residue v.AssociatedGraded (IsLocalRing.residue v.ring x) = v.initialForm 0 x :=
  v.residueLift_residue_of_mem _ _ x

theorem algebraMap_graded_residue (x : K) :
    algebraMap v.Residue v.AssociatedGraded (v.residue x) = v.initialForm 0 x := by
  rcases le_or_gt (v x) 0 with hx | hx
  · rw [v.residue_of_le hx]
    exact v.algebraMap_graded_residue_of_mem ⟨x, hx⟩
  · rw [v.residue_of_pos hx, map_zero, v.initialForm_eq_zero.mpr hx.ne']

instance : v.grading.DegreeZeroScalars v.Residue where
  hasDegree c := by
    obtain ⟨x, rfl⟩ := v.residue_surjective c
    rw [v.algebraMap_graded_residue]
    exact v.hasDegree_initialForm ..

instance (k : Type*) [Field k] [Algebra k K] [v.Trivial k] :
    IsScalarTower k v.Residue v.AssociatedGraded := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [← v.residue_algebraMap, v.algebraMap_graded_residue, v.initialForm_algebraMap]

theorem hasDegree_zero_iff {a : v.AssociatedGraded} :
    v.grading.HasDegree 0 a ↔ ∃ c, algebraMap v.Residue v.AssociatedGraded c = a := by
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := v.exists_initialForm h
    exact ⟨v.residue x, v.algebraMap_graded_residue x⟩
  · rintro ⟨c, rfl⟩; exact v.grading.hasDegree_algebraMap c

theorem proj_zero_principalSymbol (x : K) :
    v.grading.proj 0 (v.principalSymbol x) = algebraMap v.Residue v.AssociatedGraded (v.residue x) := by
  rw [v.algebraMap_graded_residue]
  by_cases h : v.value x = 0
  · rw [← h, (v.hasDegree_principalSymbol x).proj_eq, v.initialForm_value]
  · rw [(v.hasDegree_principalSymbol x).proj_eq_zero h]
    exact (v.initialForm_eq_zero.mpr fun hx ↦ h (v.value_eq hx)).symm

variable {x y : K} {d : Γ}

theorem residue_smul_principalSymbol (hx : v x = 0) (y : K) :
    v.residue x • v.principalSymbol y = v.principalSymbol (x * y) := by
  rw [Algebra.smul_def, v.algebraMap_graded_residue, v.initialForm_eq_principalSymbol hx, map_mul]

theorem residue_div_smul_principalSymbol (x : K) (hy : y ≠ 0) :
    v.residue (x / y) • v.principalSymbol y = v.grading.proj (v.value y) (v.principalSymbol x) := by
  rw [Algebra.smul_def, ← v.proj_zero_principalSymbol, ← (v.hasDegree_principalSymbol y).proj_mul_right,
    ← map_mul, div_mul_cancel₀ _ hy, zero_add]

theorem graded_proportional {a b : v.AssociatedGraded} (ha : v.grading.HasDegree d a)
    (hb : v.grading.HasDegree d b) (hb' : b ≠ 0) :
    ∃ c : v.Residue, c • b = a := by
  obtain ⟨x, rfl⟩ := v.exists_principalSymbol ha.isHomogeneous
  obtain ⟨y, hy, rfl⟩ := v.exists_principalSymbol_of_ne_zero hb hb'
  have hy' : y ≠ 0 := by simpa using hb'
  exact ⟨v.residue (x / y), by rw [v.residue_div_smul_principalSymbol x hy', v.value_eq hy, ha.proj_eq]⟩

variable {L : Type*} [Field L] (w : LogValuation L Γ)

theorem gradedMap_algebraMap_residue (f : K →+* L) (hf : ∀ x, w (f x) = v x) (c : v.Residue) :
    v.gradedMap w f (fun x ↦ (hf x).le) (algebraMap v.Residue v.AssociatedGraded c) =
      algebraMap w.Residue w.AssociatedGraded (v.residueMap w f hf c) := by
  obtain ⟨x, rfl⟩ := v.residue_surjective c
  rw [v.algebraMap_graded_residue, v.residueMap_residue, w.algebraMap_graded_residue]
  exact v.gradedMap_initialForm_of_eq _ _ _ (hf x) _

theorem gradedAlgebra_algebraMap_residue [Algebra K L] (h : ∀ x, w (algebraMap K L x) = v x)
    (c : v.Residue) :
    letI := v.gradedAlgebra w h
    letI := v.residueAlgebra w h
    algebraMap v.AssociatedGraded w.AssociatedGraded (algebraMap v.Residue v.AssociatedGraded c) =
      algebraMap w.Residue w.AssociatedGraded (algebraMap v.Residue w.Residue c) :=
  v.gradedMap_algebraMap_residue w (algebraMap K L) h c

end OAI.RingTheory.LogValuation
