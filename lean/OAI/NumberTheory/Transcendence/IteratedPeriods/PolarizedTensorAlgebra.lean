module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLiftOperations
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RJordan

/-! Kronecker sums, tensor pairings and coordinates for the monodromy weight filtration. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods
open MumfordTate.Spec MumfordTate.H Matrix Groups Filter
open scoped Kronecker

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def kroneckerSum (N : Mat m) (M : Mat n) : Mat (m × n) :=
  N ⊗ₖ 1 + 1 ⊗ₖ M

private def kroneckerLeft (n : Type) [Fintype n] [DecidableEq n] :
    Mat m →+* Mat (m × n) where
  toFun X := X ⊗ₖ 1
  map_one' := one_kronecker_one
  map_zero' := zero_kronecker _
  map_add' _ _ := add_kronecker ..
  map_mul' _ _ := by rw [← mul_kronecker_mul, one_mul]

private def kroneckerRight (m : Type) [Fintype m] [DecidableEq m] :
    Mat n →+* Mat (m × n) where
  toFun X := 1 ⊗ₖ X
  map_one' := one_kronecker_one
  map_zero' := kronecker_zero _
  map_add' := kronecker_add _
  map_mul' _ _ := by rw [← mul_kronecker_mul, one_mul]

private lemma kroneckerLeft_mul_kroneckerRight (X : Mat m) (Y : Mat n) :
    kroneckerLeft n X * kroneckerRight m Y = X ⊗ₖ Y := by
  change (X ⊗ₖ 1) * (1 ⊗ₖ Y) = _
  rw [← mul_kronecker_mul, mul_one, one_mul]

private lemma commute_kroneckerLeft_kroneckerRight (X : Mat m) (Y : Mat n) :
    Commute (kroneckerLeft n X) (kroneckerRight m Y) := by
  unfold Commute SemiconjBy
  rw [kroneckerLeft_mul_kroneckerRight]
  change _ = (1 ⊗ₖ Y) * (X ⊗ₖ 1)
  rw [← mul_kronecker_mul, mul_one, one_mul]

variable {N : Mat m} {M : Mat n}

lemma isNilpotent_kroneckerSum (h : IsNilpotent N) (k : IsNilpotent M) : IsNilpotent (kroneckerSum N M) :=
  (commute_kroneckerLeft_kroneckerRight N M).isNilpotent_add (h.map (kroneckerLeft n)) (k.map (kroneckerRight m))


open NormedSpace in
open scoped Matrix.Norms.Operator in
lemma exp_kroneckerSum (X : Mat m) (Y : Mat n) :
    exp (kroneckerSum X Y) = exp X ⊗ₖ exp Y := by
  have l : Continuous (kroneckerLeft n : Mat m →+* _) :=
    continuous_matrix fun _ _ => (continuous_id.matrix_elem ..).mul continuous_const
  have r : Continuous (kroneckerRight m : Mat n →+* _) :=
    continuous_matrix fun _ _ => continuous_const.mul (continuous_id.matrix_elem ..)
  change exp (kroneckerLeft n X + kroneckerRight m Y) = _
  have hl : kroneckerLeft n (exp X) = exp (kroneckerLeft n X) := map_exp _ l _
  have hr : kroneckerRight m (exp Y) = exp (kroneckerRight m Y) := map_exp _ r _
  rw [Matrix.exp_add_of_commute _ _ (commute_kroneckerLeft_kroneckerRight ..), ← hl, ← hr, kroneckerLeft_mul_kroneckerRight]

lemma nilpotentOrbitMatrix_kroneckerSum (X : Mat m) (Y : Mat n) (r : ℝ) :
    nilpotentOrbitMatrix (kroneckerSum X Y) r = nilpotentOrbitMatrix X r ⊗ₖ nilpotentOrbitMatrix Y r := by
  unfold nilpotentOrbitMatrix
  rw [← exp_kroneckerSum, kroneckerSum, kroneckerSum, smul_add, smul_kronecker, kronecker_smul]

lemma commute_kroneckerSum {A : Mat m} {B : Mat n}
    (h : Commute N A) (k : Commute M B) : Commute (kroneckerSum N M) (A ⊗ₖ B) := by
  unfold Commute SemiconjBy kroneckerSum
  simp only [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, h.eq, k.eq,
    Matrix.mul_one, Matrix.one_mul]


/-- Pairing on tensor products (remember `Pairing` is Hermitian). -/
def tensorPairing (P : Pairing m) (Q : Pairing n) : Pairing (m × n) where
  Q := P.Q ⊗ₖ Q.Q
  herm := by rw [Matrix.IsHermitian, conjTranspose_kronecker, P.herm.eq, Q.herm.eq]
  isUnit := Matrix.IsUnit.kronecker P.isUnit Q.isUnit
  L := P.L + Q.L

variable {P : Pairing m} {Q : Pairing n}

lemma tensorPairing_isom {A : Mat m} {B : Mat n}
    (h : P.Isom A) (k : Q.Isom B) : (tensorPairing P Q).Isom (A ⊗ₖ B) := by
  dsimp only [Pairing.Isom, tensorPairing] at *
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, h, k]

lemma tensorPairing_skew (h : P.Skew N) (k : Q.Skew M) : (tensorPairing P Q).Skew (kroneckerSum N M) := by
  dsimp only [Pairing.Skew, tensorPairing, kroneckerSum] at *
  simp only [conjTranspose_add, conjTranspose_kronecker, conjTranspose_one,
    Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [add_add_add_comm, ← add_kronecker, ← kronecker_add, h, k,
    zero_kronecker, kronecker_zero, add_zero]


abbrev tensorFiltration (F : Filtration m) (G : Filtration n) : Filtration (m × n) :=
  convSub vecTensor F G

variable {F : Filtration m} {G : Filtration n}

lemma lowers_tensorFiltration (h : Lowers N F) (k : Lowers M G) : Lowers (kroneckerSum N M) (tensorFiltration F G) := by
  intro p
  change tensorFiltration F G p ≤ Submodule.comap (kroneckerSum N M).mulVecLin (tensorFiltration F G (p - 1))
  refine convSub_le ?_
  rintro i j rfl
  refine Submodule.map₂_le.mpr fun x hx y hy => ?_
  change kroneckerSum N M *ᵥ vecTensor x y ∈ tensorFiltration F G (i + j - 1)
  rw [kroneckerSum, add_mulVec, kronecker_mulVec_vecTensor, kronecker_mulVec_vecTensor,
    one_mulVec, one_mulVec]
  apply Submodule.add_mem
  · rw [← sub_add_eq_add_sub]
    exact apply_mem_convSub _ (h i _ hx) hy
  · rw [add_sub_assoc]
    exact apply_mem_convSub _ hx (k j _ hy)

omit [DecidableEq m] [DecidableEq n] in
lemma push_tensorFiltration (A : Mat m) (B : Mat n) (F : Filtration m) (G : Filtration n) :
    push (A ⊗ₖ B) (tensorFiltration F G) = tensorFiltration (push A F) (push B G) :=
  funext fun _ => map_convSub (fun _ _ => kronecker_mulVec_vecTensor ..) _ _ _


/-! ## Monodromy and Hodge filtrations of tensor products -/

variable {ι : Type} {x : ι → ℂ} {B : PuncturedLineFamily x}

lemma hodgeFiltration_tensor (W : PuncturedLineVariation B m) (V : PuncturedLineVariation B n) {y p}
    (hp : B.IsBasedPath y p) :
    (W.tensor V).hodgeFiltration y p = tensorFiltration (W.hodgeFiltration y p) (V.hodgeFiltration y p) := by
  funext i
  dsimp only [PuncturedLineVariation.hodgeFiltration, PuncturedLineVariation.tensor, hodgeF]
  rw [hodgeSystem_tensor]
  exact (W.adapted y p hp).isMHS.exhausts.tens_F (V.adapted y p hp).isMHS.exhausts _

lemma monodromy_tensor_map (W : PuncturedLineVariation B m) (V : PuncturedLineVariation B n) (y p) :
    ((W.tensor V).mon y p).val.map (Int.castRingHom ℂ) =
      (W.mon y p).val.map (Int.castRingHom ℂ) ⊗ₖ
        (V.mon y p).val.map (Int.castRingHom ℂ) := by
  ext i j
  exact map_mul (Int.castRingHom ℂ) ((W.mon y p).val i.1 j.1) ((V.mon y p).val i.2 j.2)


/-! ## Coordinate characterization of the monodromy weight filtration -/

def IsWeightCoordinateSystem (N : Mat m) (w : m → ℤ) : Prop :=
  ∀ j (v : m → ℂ), v ∈ mw N j ↔ ∀ i, j < w i → v i = 0

variable {w : m → ℤ}

lemma IsWeightCoordinateSystem.single (h : IsWeightCoordinateSystem N w) (i) : Pi.single i 1 ∈ mw N (w i) :=
  (h ..).mpr fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj.false) _

lemma IsWeightCoordinateSystem.sum (h : IsWeightCoordinateSystem N w) (hn : IsNilpotent N) : ∑ i, w i = 0 := by
  obtain ⟨J, -⟩ := exists_standard hn
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := perm_ne_zero J.unit
    rw [← Equiv.sum_comp σ w, ← J.sum]
    exact Finset.sum_le_sum fun i _ => not_lt.mp fun hlt =>
      hσ i ((h ..).mp (J.col i) _ hlt)
  · obtain ⟨σ, hσ⟩ := perm_ne_zero (Matrix.isUnit_nonsing_inv_iff.mpr J.unit)
    rw [← J.sum, ← Equiv.sum_comp σ J.w]
    refine Finset.sum_le_sum fun i _ => not_lt.mp fun hlt => hσ i ?_
    simpa using J.compat.mp (h.single i) (σ i) hlt

lemma isWeightCoordinateSystem_of_single_mem (hn : IsNilpotent N) (mem : ∀ i, Pi.single i 1 ∈ mw N (w i))
    (sum : ∑ i, w i = 0) : IsWeightCoordinateSystem N w := by
  have h : FitsMW N 1 w := by
    refine ⟨fun i => ?_, sum⟩
    rw [show (1 : Mat m).col i = Pi.single i 1 by
      ext; simp [Matrix.col, Matrix.one_apply, Pi.single_apply]]
    exact mem i
  obtain ⟨J, -⟩ := exists_standard hn
  obtain ⟨σ, hσ⟩ := J.perm isUnit_one h
  let E := LinearEquiv.funCongrLeft ℂ ℂ σ
  let L := E.toLinearMap.comp J.P⁻¹.mulVecLin
  have inj : Function.Injective L :=
    E.injective.comp (mulVec_injective_iff_isUnit.mpr (isUnit_nonsing_inv_iff.mpr J.unit))
  intro j v
  have sub x (hx : ∀ i, j < w i → x i = 0) : x ∈ mw N j := by
    rw [← one_mulVec x, mulVec_sum_col]
    apply Submodule.sum_mem
    intro i _
    rcases le_or_gt (w i) j with hi|hi
    · exact Submodule.smul_mem _ _ (mw_mono N hi (h.1 i))
    · simp [hx i hi]
  have hit x (hx : x ∈ mw N j) i (hi : j < w i) : L x i = 0 :=
    J.compat.mp hx (σ i) ((hσ i).symm ▸ hi)
  refine ⟨fun hv => ?_, sub v⟩
  obtain ⟨x, e⟩ := LinearMap.surjective_of_injective
    (f := L.restrict fun x hx => sub _ (hit x hx))
    (fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))) ⟨v,hv⟩
  have ex : L x = v := congrArg Subtype.val e
  exact ex ▸ hit _ x.property

lemma PolarizedNilpotentLift.isWeightCoordinateSystem [Fintype ι] {W : PuncturedLineVariation B m} (f : PolarizedNilpotentLift W) :
    IsWeightCoordinateSystem f.N (fun i => f.d - (W.wt i : ℤ)) := f.mw

lemma IsWeightCoordinateSystem.tensor {w' : n → ℤ} (h : IsWeightCoordinateSystem N w) (h' : IsWeightCoordinateSystem M w')
    (hn : IsNilpotent N) (hm : IsNilpotent M)
    (mem : ∀ i j x y, x ∈ mw N i → y ∈ mw M j →
      vecTensor x y ∈ mw (kroneckerSum N M) (i + j)) :
    IsWeightCoordinateSystem (kroneckerSum N M) (fun i => w i.1 + w' i.2) := by
  refine isWeightCoordinateSystem_of_single_mem (isNilpotent_kroneckerSum hn hm) ?_ ?_
  · rintro ⟨i, j⟩
    simpa [vecTensor_single_single] using mem _ _ _ _ (h.single i) (h'.single j)
  · simp [Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.mul_sum, h.sum hn, h'.sum hm]

end OAI.NumberTheory.Transcendence.IteratedPeriods
