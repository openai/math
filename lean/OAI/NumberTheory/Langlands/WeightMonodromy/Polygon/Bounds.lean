module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Newton
public import OAI.NumberTheory.Langlands.PolygonContact
public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy

import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.Extensions.Multiset.Spread
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Weil
import OAI.NumberTheory.Langlands.PolygonGrades
import OAI.NumberTheory.Langlands.Pure
import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Spectral
import OAI.NumberTheory.Langlands.Numbers
import OAI.NumberTheory.Langlands.WeilNumber
import OAI.NumberTheory.Langlands.FinPlace.LabelFiber
import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# Hodge bounds and equality (Theorem C)
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open Analysis.Langlands ArithmeticGeometry.Langlands Extensions
open Multiset WeilDegree

variable [PeriodRings] [LocalWDData]
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {v : FinPlace F} {g : LocalWeil v.Comp}
  (hx : X.Geometric) (hg : deg g = 1) (i : QpBar p →+* ℂ)

public theorem card_exp [LocalWDTheory] (hx : X.Geometric) :
    (X.wdExponents v g i).card = X.dim := by
  rw [FRep.wdExponents, card_map, FRep.card_roots, hx.wd_dim]

omit [PeriodRings] [LocalWDData] in
public lemma exists_place_embedding {ℓ : ℕ} [Fact ℓ.Prime] :
    Nonempty (QpBar p →+* QpBar ℓ) := by
  obtain ⟨a⟩ := exists_padic_complex_equiv p
  obtain ⟨b⟩ := exists_padic_complex_equiv ℓ
  exact ⟨(a.trans b.symm).toRingHom⟩

variable [GlobalWeightMonodromy]

public theorem positiveIntegral : PositiveIntegral :=
  fun _ hx he v g hg => (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace hx v).effective he g (by rw [hg]; decide)

include hx

public lemma pure {w : ℚ} (hp : X.FactorsArith w) : (X.wd v).Pure w :=
  ((_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace hx v).common fun Y hs h => by rw [hp Y hs h]).pure

include hg

public lemma roots_weil (x) (h : x ∈ (X.wd v).r.roots g) :
    ∃ w : ℤ, HasAllNorm x ((v.q : ℝ)^((w : ℝ)/2)) := by
  simpa only [hg, Int.cast_one, one_mul] using (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace hx v).weights g x h

private lemma indep (g' : LocalWeil v.Comp) (hg' : deg g' = 1) (i' : QpBar p →+* ℂ) :
    X.wdExponents v g i = X.wdExponents v g' i' ∧
    ∀ k, X.wdUpper v g i k = X.wdUpper v g' i' k := by
  have eq (x) (h : x ∈ (X.wd v).r.roots g') :
      complexExp v.q i x = complexExp v.q i' x := by
    obtain ⟨_, hw⟩ := roots_weil hx hg' x h
    rw [hw.complexExp_weil v.one_lt_q, hw.complexExp_weil v.one_lt_q]
  have he := (common_measure (X.wd v) _ (complexExp_pow (v.q : ℝ) i)
    (hg.trans hg'.symm)).trans (Multiset.map_congr rfl eq)
  change X.wdExponents v g i = X.wdExponents v g' i' at he
  refine ⟨he, fun k => ?_⟩
  exact (common_cut (X.wd v) _ (complexExp_pow (v.q : ℝ) i) (hg.trans hg'.symm)
    (· ∈ (X.wdExponents v g i).lastN (X.dim-k))).trans (cut_congr _ fun x h => by
      rw [eq x h, he])

variable [GeoAPI] [LocalWDTheory] [LocalWDExteriorAPI]
  [AvatarAPI] [LabelledAPI]

private lemma slopes {ℓ : ℕ} [Fact ℓ.Prime] (h : v.p.val = ℓ)
    (P : QpBar p →+* QpBar ℓ) : HodgeSlopes X v g i P where
  slopes := newton positiveIntegral hx h hg P
  paired := paired_of_weil v P (v.labelFiber_nonempty P h) i _ v.one_lt_q
    (padSlope_q v h) _ (roots_weil hx hg) _ _ (fun τ => by rw [card_map, hx.ht_card])
    (newton positiveIntegral hx h hg)
  mono := (X.wd v).grades_majorized g hg _ fun x h' j => by
    have hq : (v.q : QpBar p) ≠ 0 := by exact_mod_cast (zero_lt_one.trans v.one_lt_q).ne'
    obtain ⟨_, hw⟩ := roots_weil hx hg x h'
    rw [show q (LocalWeil v.Comp) = v.q from v.resCard_comp]
    rw [padSlope_mul _ _ (zpow_ne_zero _ hq) (hw.ne_zero_of_weil v.one_lt_q),
      padSlope_zpow, padSlope_q v h, mul_one]
  spread := (newton positiveIntegral hx h hg P).spread
  indep _ hg' := common_measure _ _ (padSlope_pow _ _) (hg.trans hg'.symm)

variable [InvariantLift] [LocalAvatar] [LocalReciprocity]

private lemma bounds : HodgeBounds X v g i where
  roots x h := by obtain ⟨_,hw⟩ := roots_weil hx hg x h; exact hw.1
  grades := (X.wd v).gradesCDF
  complex := by
    obtain ⟨P⟩ := exists_place_embedding (p := p) (ℓ := v.p.val)
    exact (slopes hx hg i rfl P).paired.left
  indep := indep hx hg i
  slopes := slopes hx hg i
  contact := (contact hx hg (fun h => (slopes hx hg i h _).paired)
    fun h _ => unit_elsewhere positiveIntegral hx h hg (RingHom.id _)).1
  pure hp k := pure_fil i hg (pure hx hp) (card_exp i hx) k k.property.2.1
  covers hp := pure_fil_cover i hg (pure hx hp) (card_exp i hx)

omit hx hg

public theorem hodgeAPI : HodgeAPI where
  bounds hx _ _ hg i := bounds hx hg i
end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon
