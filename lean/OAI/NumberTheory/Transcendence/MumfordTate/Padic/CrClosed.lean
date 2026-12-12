module

public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.CrDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

/-!
# Closure properties of crystalline periods

Both crystalline and inverse-crystalline conditions are preserved
by sums, tensor products and (at unramified places) subquotients.
The crystalline condition is additionally preserved by duals,
hence yields a tensor-closed class of systems, pointwise unramified
or cofinitely. These results concern the entries criterion and
do not require de Rham hypotheses.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Groups.RSys

noncomputable section

open Arith.Local Deep MumfordTate Matrix

variable {K : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : Sys K n} {Y : Sys K m}
variable {p : Nat.Primes} {ι : qbar →+* Qpbar p}

lemma crystalline_iff_inverse :
    X.Crystalline p ι ↔ X.InverseCrystalline p ι ∧ X.dual.InverseCrystalline p ι := by
  have e : X.dual.InverseCrystalline p ι ↔
      ∀ i j, (X.pp p ι).val i j ∈ crSubring p ι := by
    rw [InverseCrystalline, dual_pp, glDual_inv_val]
    exact forall_comm
  rw [e]
  exact ⟨fun h => ⟨h.inverse, h.forward⟩, fun h => ⟨h.1,h.2⟩⟩

namespace InverseCrystalline

lemma unit : (RSys.unit K (RI K)).InverseCrystalline p ι := by
  intro i j
  rw [unit_pp, inv_one, Units.val_one, Matrix.one_apply, ite_eq_left (Subsingleton.elim ..)]
  exact one_mem _

lemma tens (hx : X.InverseCrystalline p ι) (hy : Y.InverseCrystalline p ι) :
    (X.tens Y).InverseCrystalline p ι := by
  intro i j
  rw [tens_pp, glTens_inv_val]
  exact mul_mem (hx i.1 j.1) (hy i.2 j.2)

lemma sum (hx : X.InverseCrystalline p ι) (hy : Y.InverseCrystalline p ι) :
    (X.sum Y).InverseCrystalline p ι := by
  intro i j
  rw [sum_pp, glSum_inv_val]
  rcases i with i|i <;> rcases j with j|j
  · exact hx i j
  · exact zero_mem _
  · exact zero_mem _
  · exact hy i j

lemma reindex (hx : X.InverseCrystalline p ι) (e : n ≃ m) :
    (X.reindex e).InverseCrystalline p ι := by
  intro i j
  rw [reindex_pp, glReindex_inv_val]
  exact hx (e.symm i) (e.symm j)

lemma lineTwist {t : Sys K Unit}
    (hx : X.InverseCrystalline p ι) (ht : t.InverseCrystalline p ι) :
    (X.lineTwist t).InverseCrystalline p ι := by
  rw [lineTwist_eq_tens]
  exact (hx.tens ht).reindex _

variable [NumberField K]

private lemma sandwich (hy : Y.InverseCrystalline p ι)
    (hu : localField K ι ≤ unram p) {A : Matrix n m ℂ} {B : Matrix m n ℂ}
    (ha : IsRationalPoint ℚ A) (hb : IsRationalPoint K B)
    (e : ((X.pp p ι)⁻¹).val = A * (((Y.pp p ι)⁻¹).val * B)) :
    X.InverseCrystalline p ι := by
  obtain ⟨_,rfl⟩ := isRationalPoint_matrix_iff_range.mp ha
  obtain ⟨_,rfl⟩ := isRationalPoint_matrix_iff_range.mp hb
  intro i j
  rw [e]
  exact sum_mem fun _ _ => mul_mem (crSubring_rat ..)
    (sum_mem fun _ _ => mul_mem (hy ..) (crSubring_base hu _))

omit [NumberField K] in
private lemma comm {f : Matrix m n ℂ} (hf : X.IsHom Y f) :
    ((Y.pp p ι)⁻¹).val * X.dR Y f = f * ((X.pp p ι)⁻¹).val := by
  rw [← Matrix.mul_one (X.dR Y f), ← (X.pp p ι).mul_inv,
    ← Matrix.mul_assoc (X.dR Y f), hf.pp_comm,
    Matrix.mul_assoc _ f, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

lemma mono (hy : Y.InverseCrystalline p ι) (hu : localField K ι ≤ unram p)
    {f : Matrix m n ℂ} (hf : X.IsHom Y f) (hi : Function.Injective f.mulVec) :
    X.InverseCrystalline p ι := by
  obtain ⟨_,hr,e⟩ := hf.rat.exists_leftInverse hi
  apply hy.sandwich hu hr hf.rat_dR
  rw [comm hf, ← Matrix.mul_assoc, e, Matrix.one_mul]

lemma epi (hx : X.InverseCrystalline p ι) (hu : localField K ι ≤ unram p)
    {f : Matrix m n ℂ} (hf : X.IsHom Y f) (hs : Function.Surjective f.mulVec) :
    Y.InverseCrystalline p ι := by
  obtain ⟨_,hr,e⟩ := hf.rat_dR.exists_rightInverse ((msurj_dR ..).mpr hs)
  apply hx.sandwich hu hf.rat hr
  rw [← Matrix.mul_assoc, ← comm hf, Matrix.mul_assoc, e, Matrix.mul_one]

lemma subquotient (hy : Y.InverseCrystalline p ι) (hu : localField K ι ≤ unram p)
    (h : X.Subquotient Y) :
    X.InverseCrystalline p ι := by
  obtain ⟨_,_,_,_,hf,hi,hg,hs⟩ := h
  exact (hy.mono hu hf hi).epi hu hg hs

end InverseCrystalline

namespace Crystalline

lemma dualInverse (hx : X.Crystalline p ι) : X.dual.InverseCrystalline p ι :=
  (crystalline_iff_inverse.mp hx).2

lemma unit : (RSys.unit K (RI K)).Crystalline p ι := by
  rw [crystalline_iff_inverse, dual_unit]
  exact ⟨.unit,.unit⟩

lemma tens (hx : X.Crystalline p ι) (hy : Y.Crystalline p ι) :
    (X.tens Y).Crystalline p ι := by
  rw [crystalline_iff_inverse, dual_tens]
  exact ⟨hx.inverse.tens hy.inverse, hx.dualInverse.tens hy.dualInverse⟩

lemma sum (hx : X.Crystalline p ι) (hy : Y.Crystalline p ι) :
    (X.sum Y).Crystalline p ι := by
  rw [crystalline_iff_inverse, dual_sum]
  exact ⟨hx.inverse.sum hy.inverse, hx.dualInverse.sum hy.dualInverse⟩

lemma dual (hx : X.Crystalline p ι) : X.dual.Crystalline p ι := by
  rw [crystalline_iff_inverse, dual_dual]
  exact ⟨hx.dualInverse, hx.inverse⟩

lemma subquotient [NumberField K] (hy : Y.Crystalline p ι)
    (hu : localField K ι ≤ unram p) (h : X.Subquotient Y) :
    X.Crystalline p ι :=
  crystalline_iff_inverse.mpr
    ⟨hy.inverse.subquotient hu h, hy.dualInverse.subquotient hu h.dual⟩

lemma tensorClosed [NumberField K] (hu : localField K ι ≤ unram p) :
    Pred.TensorClosed (K := K) (fun _ _ _ X => X.Crystalline p ι) where
  unit := unit
  sum _ _ _ _ _ _ _ _ := sum
  tens _ _ _ _ _ _ _ _ := tens
  dual _ _ _ _ := dual
  subquotient _ _ _ _ _ _ _ _ h := subquotient h hu

variable {t : Sys K Unit}

lemma lineTwist (hx : X.Crystalline p ι) (ht : t.Crystalline p ι) :
    (X.lineTwist t).Crystalline p ι := by
  rw [crystalline_iff_inverse, dual_lineTwist]
  exact ⟨hx.inverse.lineTwist ht.inverse, hx.dualInverse.lineTwist ht.dualInverse⟩

lemma linePow (ht : t.Crystalline p ι) (a : ℤ) : (t.linePow a).Crystalline p ι := by
  induction a using Int.induction_on with
  | zero => rw [linePow_zero]; exact unit
  | succ _ ih => rw [linePow_add, linePow_one]; exact ih.lineTwist ht
  | pred _ ih => rw [sub_eq_add_neg, linePow_add, linePow_neg_one]; exact ih.lineTwist ht.dual

lemma tateTwist (hx : X.Crystalline p ι) (ht : t.Crystalline p ι) (a : ℤ) :
    (X.tateTwist t a).Crystalline p ι :=
  hx.lineTwist (ht.linePow a)

end Crystalline

lemma InverseCrystalline.tateTwist (hx : X.InverseCrystalline p ι)
    {t : Sys K Unit} (ht : t.Crystalline p ι) (a : ℤ) :
    (X.tateTwist t a).InverseCrystalline p ι :=
  hx.lineTwist (ht.linePow a).inverse

lemma Crystalline.tensorClosed_eventual [NumberField K] :
    Pred.TensorClosed (K := K)
      (fun _ _ _ X => ∀ᶠ p in Filter.cofinite, ∀ ι, X.Crystalline p ι) where
  unit := .of_forall fun _ _ => Crystalline.unit
  sum _ _ _ _ _ _ _ _ h g := by
    filter_upwards [h,g] with p h g ι
    exact (h ι).sum (g ι)
  tens _ _ _ _ _ _ _ _ h g := by
    filter_upwards [h,g] with p h g ι
    exact (h ι).tens (g ι)
  dual _ _ _ _ h := by
    filter_upwards [h] with p h ι
    exact (h ι).dual
  subquotient _ _ _ _ _ _ _ _ h sub := by
    filter_upwards [h,eventually_localField_le_unram K] with p h hu ι
    exact (h ι).subquotient (hu ι) sub

end
end OAI.NumberTheory.Transcendence.Groups.RSys
