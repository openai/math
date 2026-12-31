module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.TailGuard
public import OAI.NumberTheory.Langlands.MGL.Maps
public import OAI.NumberTheory.Langlands.MGL.Quot
import OAI.NumberTheory.Langlands.MahlerProof
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.VecHeight

/-!
# Diagonal flag prevents escape of labels

If g respects the line estimate at all places for a given
diagonal, then the rational row Mahler lower bound is uniform
under compact variation of g and the diagonal *clock vector*.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

open Analysis.Langlands

open MGL Matrix

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)

@[expose] public def Level (g : G) (z : Fin n → Idele F) :=
  ∀ v, HoldsLine (eval v g) (fun i => Idele.eval v (z i))

private lemma floor {g : G} {z} (h : Level g z) {x : Fin n → F} (hx : x ≠ 0) :
    ∃ i, (Idele.modulus F (z i) : ℝ) ≤
      rowVolume ((algebraMap F _ ∘ x) ᵥ* (g * MGL.diag z).val) * height g := by
  classical
  let T := Finset.univ.filter (x · ≠ 0)
  have ne : T.Nonempty :=
    (Function.ne_iff.mp hx).imp fun _ n => Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩
  let i := T.min' ne
  have hi : x i ≠ 0 := (Finset.mem_filter.mp (T.min'_mem ne)).2
  have p := Idele.placeProd_modulus (Idele.principal F (Units.mk0 _ hi))
  rw [Idele.modulus_principal] at p
  have c := p.mul (Idele.placeProd_modulus (z i))
  refine ⟨i,le_trans (le_of_eq (one_mul _).symm) (c.le
    (((regularRow_rat hx).vecMul _).placeProd.mul (placeProd_height _)) ?_)⟩
  intro v
  rw [rowEval_vecMul,map_mul,eval_diag]
  refine h v i (fun j => algebraMap F v.Comp (x j)) ?_ ?_
  · intro j hj
    have : x j = 0 := by
      by_contra n
      exact hj.not_ge (T.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩))
    rw [this,map_zero]
  · exact (map_ne_zero (algebraMap F v.Comp)).mpr hi

@[expose] public def age (z : Fin n → Idele F) (i) := (Idele.time F (z i)).toAdd

private lemma weight (z : Fin n → Idele F) :
    (logDet (MGL.diag z)).toAdd = -∑ i, age z i := by
  have h : GeneralLinearGroup.det (MGL.diag z) = ∏ i, z i := by
    apply Units.ext
    change Matrix.det (diagonal fun i => (z i).val) = _
    rw [det_diagonal]
    exact (map_prod (Units.coeHom (Adele F)) z _).symm
  unfold logDet
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,h,map_prod,map_prod,toAdd_prod]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (neg_neg _).symm

private lemma stamp (z : Fin n → Idele F) (i) :
    Real.exp (-age z i) = (Idele.modulus F (z i) : ℝ) := by
  unfold age
  rw [Idele.time_apply, ← coe_negLogEquiv_symm_apply, negLogEquiv.symm_apply_apply]

public lemma traffic [NeZero n] {T : Set (Fin n → ℝ)} (t : IsCompact T)
    {K : Set G} (k : IsCompact K) :
    ∃ C, IsCompact C ∧ ∀ g ∈ K, ∀ z, age z ∈ T → Level g z →
      toAuto (g * MGL.diag z) ∈ C := by
  let f := fun p : G × (Fin n → ℝ) =>
    ((logDet p.1).toAdd - ∑ i, p.2 i)
  have g : Continuous (fun p : G => (logDet p).toAdd) := continuous_logDet
  have c : Continuous f := (g.comp continuous_fst).sub (by fun_prop)
  obtain ⟨R,hR⟩ := (k.prod t).exists_bound_of_continuousOn c.continuousOn
  obtain ⟨H,hH⟩ := k.exists_bound_of_continuousOn continuous_height.continuousOn
  let h := max H 1
  have pos : 0 < h := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨M,hM⟩ := t.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨C,hC,mahler⟩ := compact_rows (n:=n) (F:=F) R (div_pos (Real.exp_pos (-M)) pos)
  refine ⟨_,hC.image continuous_toAuto,?_⟩

  intro g hg z hz lvl
  have bdet : |(logDet (g * MGL.diag z)).toAdd| ≤ R := by
    rw [map_mul, toAdd_mul,weight]
    exact hR (g,age z) ⟨hg,hz⟩
  have rows (x) (ne : x ≠ 0) :
      Real.exp (-M) / h ≤
        rowVolume ((algebraMap F _ ∘ x) ᵥ* (g * MGL.diag z).val) := by
    obtain ⟨i,e⟩ := floor lvl ne
    rw [div_le_iff₀ pos]
    have lo : Real.exp (-M) ≤ Real.exp (-age z i) :=
      Real.exp_le_exp.mpr <| neg_le_neg <|
        (le_abs_self _).trans ((norm_le_pi_norm _ _).trans (hM _ hz))
    rw [stamp] at lo
    exact (lo.trans e).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((hH _ hg).trans (le_max_left ..)))
      (((regularRow_rat ne).vecMul _).pos.le))
  obtain ⟨γ,inC⟩ := mahler _ bdet rows
  exact ⟨_,inC,toAuto_rat_mul ..⟩
