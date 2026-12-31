module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Threshold
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Full
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Spine
import OAI.NumberTheory.Langlands.FRep.GeoFactors
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.RootsMap
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.Param.TimeUnitary
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Bridge
import OAI.NumberTheory.Langlands.BridgeFactors
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.Param.EulerPart
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.ArithmeticGeometry.Langlands.HeightProof.Denominator

/-! Height sharpening from the spine. -/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup WeightMonodromy FRep WeilDegree Real ArithmeticGeometry.Langlands.HeightProof

open _root_.NumberField IntermediateField

private lemma house_bound {x : ℂ} {r : ℝ} (hx : HasAllNorm x r)
    (hr : 1 ≤ r) (hi : IsIntegral ℤ x) :
    weilHeight x ≤ log r := by
  let E := ℚ⟮x⟯
  have fd : FiniteDimensional ℚ E := adjoin.finiteDimensional hx.1.isIntegral
  let : NumberField E := @NumberField.mk E _ _ fd
  let y : E := ⟨x, mem_adjoin_simple_self ℚ x⟩
  let i := E.val.toRingHom
  have hy : HasAllNorm y r := (hasAllNorm_map_iff i).mp hx
  have h : IsIntegral ℤ y := (isIntegral_algHom_iff (i.toIntAlgHom) i.injective).mp hi
  rw [show x = i y from rfl, weilHeight_map]
  apply (weilHeight_le_house h).trans
  exact log_le_log (one_pos.trans_le (le_max_left ..))
    (max_le hr ((pi_norm_le_iff_of_nonneg (zero_le_one.trans hr)).mpr
      fun σ => ((hy.map σ).norm).le))

private lemma heightened (q d : ℕ) (hq : 1 < q)
    {x : ℂ} (hx : HasAllNorm x 1) (hi : IsIntegral ℤ ((q : ℂ)^d * x)) :
    weilHeight x ≤ 2*d*log q := by
  have q1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq.le
  have a : HasAllNorm ((q : ℂ)^d) ((q : ℝ)^d) := (hasAllNorm_natCast q).pow d
  have b : HasAllNorm ((q : ℂ)^d * x) ((q : ℝ)^d) := by simpa using a.mul hx
  rw [← mul_div_cancel_left₀ x (show (q : ℂ)^d ≠ 0 from pow_ne_zero _ (by
    exact_mod_cast Nat.ne_zero_of_lt hq))]
  apply (weilHeight_div_le b.1 a.1).trans
  rw [weilHeight_pow, weilHeight_natCast]
  have h := house_bound b (one_le_pow₀ q1) hi
  rw [log_pow] at h
  linarith

variable [PeriodRings] [LocalWDData]
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]

private lemma wdField [UniformModels] (ι : QpBar p ≃+* ℂ)
    {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric) (hs : X.Semisimple) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
      ∀ v g, ι ((X.wd v).r.char g) ∈ E := by
  let j : AlgClosure ℚ →+* QpBar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨E, hE, h⟩ := UniformModels.field j hg hs
  let k := (ι.toRingHom.comp (j.comp (algebraMap E _))).toRatAlgHom
  refine ⟨k.fieldRange, k.equivFieldRange.toLinearEquiv.finiteDimensional, fun v g => ?_⟩
  have hx : (X.galRes (.id F)).withTate.TensorGenerated X := by
    rw [X.galRes_id]
    exact .sub .self (X.ses_prod _).embeds
  obtain ⟨D, iso⟩ := h _ hx v
  rw [← iso.r.char, WD.r_map, char_map]
  exact ⟨_, rfl⟩

variable [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.Spine] [Backbone] [ReciprocitySpine] [UniformModels]

theorem thresholdStep {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] :
    Threshold T.K := by
  intro F _ _ e P d hu ha
  obtain ⟨ι⟩ := exists_padic_complex_equiv 2
  have hi : P.LAlg := by
    intro σ a h
    obtain ⟨m, -, rfl⟩ := ha σ a h
    exact ⟨m, by simp⟩
  obtain ⟨Y, hy, sy⟩ := Backward.autImage ι hi
  let X := Y.ss
  have hg : X.Geometric := hy.ss
  have s : Satake ι X P := sy.of_char Y.char_ss
  have hw : X.HasWeight ι 0 := (s.hasWeight_iff _).mp (by simpa)
  have ht : X.HTRange (-d) d := by
    intro τ i h
    have eq := (ArchMatch.spec (K := T.K) e hg hw).1 τ
    rw [s.aut_eq] at eq
    obtain ⟨m, b, r⟩ := ha _ _ (eq.symm ▸ (Multiset.mem_map.mpr ⟨i, h, rfl⟩))
    have : 0+2*i = 2*m := congrArg Prod.fst r
    obtain rfl : i=m := by omega
    exact abs_le.mp b
  obtain ⟨E, hE, eE⟩ := wdField ι hg Y.semisimple_ss
  refine ⟨E, hE, fun v hv z hz => ?_⟩
  let g := frob (LocalWeil v.Comp)
  have hD := FinMatch.toParam (K := T.K) e hg hw v
  rw [s.aut_eq] at hD
  have hr : P.roots z = ((X.wd v).r.roots g).map ι := by
    rw [hv.roots_eq hz (LocPlaced.aFrob_mem e v)]
    unfold aFrob
    have hp := (unramified_locFin P v).mpr hv
    rw [← Param.roots_comp]
    change (P.locFin v).roots ((ContinuousMonoidHom.inl ..) g) = _
    rw [← Param.roots_comp, hp.comp_inl, ← hD, WD.weilPart_toParam,
      FRep.roots_toParam, WD.r_map, roots_map]
    rfl
  constructor
  · intro j
    rw [← Param.sum_roots, Param.roots_zpow, hr]
    have h := eE v (g^j)
    rw [← sum_roots, roots_zpow, map_multiset_sum] at h
    simpa [Multiset.map_map, Function.comp_def] using h
  · intro x hx
    have hx1 := hu.norm_root hx
    obtain ⟨a, h, rfl⟩ := Multiset.mem_map.mp (hr ▸ hx)
    have wt := _root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace hg v
    obtain ⟨_, w⟩ := wt.weights g a h
    have w := w.map ι
    rw [← w.norm, hx1] at w
    have hi : IsIntegral ℤ ((v.q : ℂ)^d * ι a) := by
      have hi := (wt.integral ht g (by simp [g]) a h).1.map ι.toRingHom.toIntAlgHom
      simpa [g] using hi
    exact ⟨hi, heightened _ _ v.one_lt_q w hi⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
