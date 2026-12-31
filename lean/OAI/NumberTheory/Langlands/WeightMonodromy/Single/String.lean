module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Single.Bound
public import OAI.NumberTheory.Langlands.WeightMonodromy.Single
public import OAI.NumberTheory.Langlands.WD.SquareCriterion
public import OAI.NumberTheory.Langlands.WD.FssCriterion
import OAI.NumberTheory.Langlands.Jordan.NullityOp
import OAI.NumberTheory.Langlands.WD.EndOp
import OAI.NumberTheory.Langlands.WDTate
import OAI.NumberTheory.Langlands.WD.PureBounds

/-!
# The string-end test and square criterion
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Single

open WeilDegree FRep Jordan

variable [WD.FssCriterion]

private theorem fss {W k : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    [Field k] [CharZero k] [IsAlgClosed k]
    {D : WD k W} {w : ℤ}
    (h : Bound (D.tensor (D.dual.tate w)).coinv w) :
    D.Fss := by
  apply (WD.fss_iff_ad_coinv D (g := frob W) (by simp)).mpr
  rw [WD.tensor_tate,WD.coinv_tate] at h
  let R := (D.tensor D.dual).coinv
  let c : k := (q W : k) ^ w
  have hc : c ≠ 0 := zpow_ne_zero _ (by
    exact_mod_cast (one_pos.trans one_lt_q).ne')
  have e : (R.tateWeil w).ρ (frob W) = c • R.ρ (frob W) :=
    LinearMap.ext fun x => by simpa [c] using R.tateWeil_apply w (frob W) x
  apply (semisimpleAt_smul _ hc _).mp
  rw [mul_one,← e]
  apply h.semi _ (by simp)
  simpa using (hasAllNorm_natCast (k := k) (q W)).zpow w

public theorem criterion [WD.SquareCriterion]
    [LocalWDData] {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)) (v : FinPlace F) (w : ℕ) :
    let D := X.wd v
    let E := D.dual.tate w
    Bound (D.tensor D).coinv w →
    Bound (E.tensor E).coinv w →
    Bound (D.tensor E).coinv w →
    SingleAwayProperties X v w := by
  intro D E dd ee de
  have pos : 0 < deg (frob (LocalWeil v.Comp)) := by simp
  have pure : D.Pure w := by
    apply WD.pure_of_squareBound _ _ w pos
    · exact fun x h => (dd.roots _ pos x h).2
    · rw [Int.cast_natCast,show 2*(w:ℝ)-w = w by ring]
      exact fun x h => (ee.roots _ pos x h).2
  have integral g (hg : 0 < deg g) : ∀ x ∈ D.r.roots g, IsIntegral ℤ x :=
    WD.isIntegral_of_square D hg (fun x h => (dd.roots g hg x h).1)
  exact ⟨pure,fss (w := w) (by simpa), integral,
    pure.N_pow_eq_zero pos (integral _ pos) (by simp)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Single
