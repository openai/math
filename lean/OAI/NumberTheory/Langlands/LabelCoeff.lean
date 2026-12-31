module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic.Conjugate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.Plaque.Geo.OK.Correlation
public import OAI.NumberTheory.Langlands.GeoOne

/-!
# The cuspidal weight and its minuscule eigenvalues

Single-slot geometry uses `l.action` (install locally if needed).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MGL LatticeModifications

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable (l : S.Scope p)

namespace LatticeModifications.FieldSetup.Scope

variable [HaveLocale]

abbrev weightsUnit :
    letI := (l.setting Unit).action; l.Weight ≃L[ℂ] (l.setting Unit).plaques.weights :=
  letI := l.action; l.geometry_OK.oneWeight

lemma weightsUnit_rep (j : Unit → l.J) (x : l.Weight) :
    letI := (l.setting Unit).action
    l.weightsUnit (l.weightRep (j ()) x) =
      (l.setting Unit).plaques.rep j (l.weightsUnit x) :=
  letI := l.action; l.geometry_OK.oneWeight_rep j x

abbrev corr (Ω : Jordan (Offset.Haar S.n F S.b)) :
    l.Weight →L[ℂ] l.Weight →L[ℂ] ℂ :=
  letI := l.action; l.geometry_OK.offsetKernel Ω

abbrev diagKernel : l.Weight →L[ℂ] l.Weight →L[ℂ] ℂ :=
  letI := l.action; l.geometry_OK.selfKernel

end LatticeModifications.FieldSetup.Scope

namespace ArithmeticShtukas.Basic

variable (B : Basic F S.n S.conductor S.b) [HaveLocale]

open Plaques MulOpposite

lemma invariant (d) (j : l.J) (h : j ∈ J.unit _ _ _ _) :
    letI := l.action; B.Φ (op j • d) = B.Φ d :=
  B.level _ (S.b.inv_mem (l.insert_mem j h))


def weight : l.Weight := by
  letI := l.action
  refine ⟨mkFun B.Φ B.exists_bound.choose B.exists_bound.choose_spec,
    l.geometry_OK.weight_of_C₀ _ B.continuous B.vanish ?_ (J.Valid.co ..)
      (fun d j h => B.invariant l d j h)⟩
  intro d w
  exact B.level _ (S.b.inv_mem w.2.1)

lemma weight_apply (d) : (B.weight l).val d = B.Φ d := rfl

lemma fixed_weight (j : l.J) (h : j ∈ J.unit _ _ _ _) :
    l.weightRep j (B.weight l) = B.weight l :=
  Subtype.ext (bfun_ext fun d => B.invariant l d j h)

lemma diagonal_weight : l.diagKernel (B.mate.weight l) (B.weight l) = 1 :=
  B.norm

lemma corr_weight (Ω : Jordan (Offset.Haar S.n F S.b)) :
    l.corr Ω (B.mate.weight l) (B.weight l) = B.coeff Ω :=
  letI := l.action; l.geometry_OK.offsetKernel_apply Ω _ _

variable [DecidableEq (AbovePrime F p)] (v : AbovePrime F p)

omit [HaveLocale] in
lemma insert_single (g : MGL S.n v.1.Comp) :
    insertPrime (Pi.mulSingle v g) = single v.1.toPlace g := by
  classical
  apply ext_eval
  intro w
  rw [eval_insertPrime]
  cases w with
  | infinite w => exact (eval_single_of_ne (by simp) _).symm
  | finite w =>
    by_cases h : w = v.1
    · subst w
      simp [factorsPrime,v.2]
    · rw [eval_single_of_ne (by simpa)]
      rw [factorsPrime]
      split
      · exact Pi.mulSingle_eq_of_ne (by simpa [← Subtype.coe_inj]) _
      · rfl


lemma eigen_weight (lift : AtPrime S.n F p → l.J)
    (left : ∀ g, l.localize (lift g) = g) (r : ℕ) (hr : r ≤ S.n) :
    ∑ c : Satake.Cell S.n v.1.Comp r,
      l.weightRep (lift (Pi.mulSingle v c.rep)) (B.weight l)
      = Satake.eigen S.n v.1.Comp (B.roots v.1) r • B.weight l := by
  ext d
  rw [Submodule.coe_sum, Submodule.coe_smul_of_tower, BFun.sum_apply, BFun.smul_apply, weight_apply,
    smul_eq_mul, ← B.hecke (by rw [v.2]; exact l.level) r hr d]
  refine Finset.sum_congr rfl fun c _ => ?_
  change B.Φ ((insertPrime (l.localize (lift (Pi.mulSingle v c.rep))))⁻¹ • d) = _
  rw [left,insert_single]

end ArithmeticShtukas.Basic
end OAI.NumberTheory.Langlands
