module

public import OAI.RepresentationTheory.Langlands.SCusp.Slope
public import OAI.RepresentationTheory.Langlands.SCusp.LiftShift
public import OAI.NumberTheory.Langlands.BZCuspidality
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.MGL.Cartan
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Applying the Cartan decomposition to the slope criterion; cuspidality implies `Hollow`
-/

public noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}

omit [LocalFld K] [IsUltrametricDist K] in
lemma hollow_cusp {π : SmRep (MGL n K)} (hc : Cuspidal π) : Hollow π := by
  rintro b ⟨f,hf⟩ ⟨t,ht⟩
  let w := Tuple.sort b
  let S := Finset.univ.filter (fun i => b (w i))
  have hm (i) : i ∈ S ↔ b (w i) = true := by simp [S]
  let a := S.min' ⟨w⁻¹ t,(hm _).mpr (by simpa)⟩
  have eq (i) : b i = true ↔ a ≤ w⁻¹ i := by
    constructor
    · exact fun h => S.min'_le _ ((hm _).mpr (by simpa))
    intro h
    have : b (w a) ≤ b (w (w⁻¹ i)) := Tuple.monotone_sort b h
    apply top_unique
    simpa [(hm a).mp (S.min'_mem _)] using this
  have ha : 0 < a.val :=
    Nat.zero_le _ |>.trans_lt (Fin.val_fin_lt.mpr
      (lt_of_not_ge fun h => (eq f).not.mp (by simp [hf]) h))
  let s := Blocks.bin a.val (n - a.val) (Nat.add_sub_of_le a.isLt.le)
  have van : Vanishes π (s.unipotent K) := hc _ _ _ ha (by omega)
  let x := weyl K w
  refine ⟨(s.unipotent K).map (MulAut.conj x), van.conjugates x
    (fun g hg => ⟨g,hg,rfl⟩), ?_⟩
  rintro _ ⟨g,hg,rfl⟩ i j h
  have hs (k) : b k = s.idx (w⁻¹ k) :=
    Bool.eq_iff_iff.mpr ((eq k).trans (Blocks.idx_bin_eq_true _ _).symm)
  rw [hs, hs]
  by_contra! le
  apply h
  change ((weyl K w * g * (weyl K w)⁻¹).val - (1 : Matrix (Fin n) (Fin n) K)) i j = 0
  rw [Matrix.sub_apply, weyl_conj_apply, s.mem_unipotent.mp hg le]
  simp [Matrix.one_apply]

lemma exists_slopes (g : MGL n K) :
    ∃ a, Slopes g a ∧ ordInt (det g : K) = ∑ i, a i := by
  obtain ⟨k,k',a,_,rfl⟩ := cartan g
  refine ⟨a, ?_, ?_⟩
  · have fm (u : maxK n K) : Film 0 0 0 u.val.val (residue n K u).val := by
      intro i j
      rw [residue_apply]
      simp only [cost, Pi.zero_apply, sub_zero, add_zero]
      simpa using Foil.at_zero (((integersEquiv n K).symm u).val i j)
    let d := diag (fun i => uniformizer K ^ a i)
    have fd : Film 0 (fun i => a i) 0 d.val 1 := by
      rw [val_diag, ← Matrix.diagonal_one]
      apply Film.diagonal
      intro i
      simpa [cost, key] using Foil.pow (K := K) (a i)
    refine ⟨k.val * d, k'.val, residue n K k', residue n K k, rfl, fm _, ?_⟩
    simpa using (fm k).mul fd
  · have val (u : maxK n K) : ordInt (det u.val : K) = 0 := by
      apply WithTop.coe_inj.mp
      rw [coe_ordInt (det u.val).ne_zero, WithTop.coe_zero, ord_eq_zero]
      exact norm_det_of_mem_maxK u.prop
    rw [map_mul, Units.val_mul, ordInt_mul (Units.ne_zero _) (Units.ne_zero _), val k',
      add_zero, map_mul, Units.val_mul, ordInt_mul (Units.ne_zero _) (Units.ne_zero _),
      val k, zero_add, det_diag]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [Finset.prod_insert h, Finset.sum_insert h, Units.val_mul,
        ordInt_mul (Units.ne_zero _) (Units.ne_zero _), ih, Units.val_zpow_eq_zpow_val,
        ordInt_zpow, ordInt_uniformizer, mul_one]

end OAI.RepresentationTheory.Langlands.SCusp
