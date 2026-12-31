module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Single.Local
public import OAI.NumberTheory.Langlands.WD.Fss
public import OAI.NumberTheory.Langlands.WDPurity
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.WD.PureOps
import OAI.NumberTheory.Langlands.WeilRepresentationWeights
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# WD and actual action away from coefficient prime
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Result

open FRep WeilDegree LocalWeil

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)}

variable (hx : X.TraceOK) {v : FinPlace F} (hv : v.p.val ≠ p)

include hx hv

theorem actual_roots (g : LocalWeil v.Comp) :
    (X.loc v).roots (toGalois _ g) = (X.wd v).r.roots g :=
  ((Single.localGeo hv hx).localWD_roots (by rwa [v.resChar_comp]) g).symm

open Module Module.End _root_.Polynomial in
theorem actual_semi (h : (X.wd v).Fss) (g : LocalWeil v.Comp) (hg : deg g ≠ 0) :
    IsSemisimple ((X.loc v).ρ (toGalois _ g)) := by
  obtain ⟨e,he⟩ := (Single.localGeo hv hx).localWD_conj (by rwa [v.resChar_comp]) hg
  rw [← he]
  have hs := ((X.wd v).fss_iff hg).mp h
  refine isSemisimple_of_squarefree_aeval_eq_zero hs.minpoly_squarefree ?_
  change aeval ((e.conjAlgEquiv (QpBar p)).toAlgHom ((X.wd v).r.ρ g)) _ = _
  rw [aeval_algHom_apply,minpoly.aeval,map_zero]


theorem realize_aFrob :
    ∃ g : LocalWeil v.Comp, deg g = 1 ∧ X.aFrobRoots v = (X.wd v).r.roots g := by
  obtain ⟨g,e,hg⟩ := exists_lift_na (AbsGal.aFrob v.Comp) 1 (by simp)
  exact ⟨g,hg,by rw [← actual_roots hx hv,e]; rfl⟩

omit hv

theorem weight_good {w : ℝ} (good : X.Good v) (pure : (X.wd v).Pure w)
    (g : LocalWeil v.Comp) (hg : deg g = 1) :
    ∀ x ∈ (X.wd v).r.roots g, HasAllNorm x ((v.q : ℝ) ^ (w/2)) := by
  have z : (X.wd v).Unramified :=
    ((Single.localGeo good.1 hx).localWD_unramified_iff
      (by rw [v.resChar_comp]; exact good.1)).mpr good.2
  have h := (WD.pureFor_of_N_eq_zero z.1).mp pure
  intro x hx
  have h' := h.hasNorm (X.wd v).openKer hx
  rw [hg,Int.cast_one,one_mul,q_eq,v.resCard_comp] at h'
  exact h'

theorem weight_frob {w : ℝ} (good : X.Good v) (pure : (X.wd v).Pure w) :
    ∀ x ∈ X.aFrobRoots v, HasAllNorm x ((v.q : ℝ) ^ (w/2)) := by
  obtain ⟨g,hg,e⟩ := realize_aFrob hx good.1
  rw [e]
  exact weight_good hx good pure g hg

end OAI.NumberTheory.Langlands.WeightMonodromy.Result
