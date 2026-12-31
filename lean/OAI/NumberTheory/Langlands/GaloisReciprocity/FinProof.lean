module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.IsobarProof
public import OAI.NumberTheory.Langlands.GaloisReciprocity.FinGlobal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Spine
public import OAI.NumberTheory.Langlands.WD.PureTheory
public import OAI.NumberTheory.Langlands.LocalWDAPI
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.WD.WDFactorsMap
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.BridgeFactors
import OAI.NumberTheory.Langlands.WD.PureConsequences
import OAI.NumberTheory.Langlands.FRep.GeoFactors
import OAI.NumberTheory.Langlands.WD.MapClass
import OAI.NumberTheory.Langlands.WD.MapFss
import OAI.NumberTheory.Langlands.MapPurity
import OAI.NumberTheory.Langlands.PositiveCharacter
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.FRep.RootsMap
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-! Purity comparison discharging the global argument's WD inputs.

* Away: both sides are complex pure after coefficient transport, and
  FSS; the negative-degree match identifies actual WD classes.
* Cross-prime comparison: simple representations matching cofinite
  arithmetic traces in ℂ. Algebraicity converts this to `SameTrace`;
  exact WD comparison in P7 then gives equality of actual WD classes.
* Non-semisimple representations: still pure at each place; WD Weil
  character invariant by semisimplifying the global representation;
  infer the FSS match.
 -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open WeightMonodromy

open WeilDegree _root_.Filter

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W] [TotallyDisconnectedSpace W]

lemma actual_char {D : WD ℂ W} {R : Param (W × SU2)} (h : D.cl = R.wd) :
    D.r.char = R.weilPart.char := by
  have ht : D.toParam = R := by simpa using congrArg WD.Class.toParam h
  rw [← ht, WD.weilPart_toParam]
  rfl

lemma toParam_eq [WD.PureTheory] {D : WD ℂ W} {R : Param (W × SU2)} {w : ℤ}
    (hd : D.CPure (-w)) (hr : (R.twist (w/2)).Unitary)
    (hc : ∀ g, deg g < 0 → D.r.char g = R.weilPart.char g) : D.toParam = R := by
  let S := R.wd.out
  have ht : S.toParam = R := R.toParam_wd
  have hs : S.CPure (-w) := by simpa [WD.cpure_iff_unitary, ht] using hr
  rw [← ht, WD.toParam_eq_iff, hd.iso_fss_iff_char hs]
  suffices ∀ g, deg g < 0 → D.r.char g = S.r.char g from FRep.char_eq_iff_neg.mpr this
  simpa [actual_char (D := S) (R := R) R.wd.cl_out] using hc

section

variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
  {X : FRep (QpBar p) (AbsGal F)}
  (v : FinPlace F)

lemma char_wd_ss [GeoAPI] [LocalWDTheory] (h : X.Geometric) :
    (X.ss.wd v).r.char = (X.wd v).r.char := by
  induction X using FRep.ses_induction with
  | zero X h0 =>
    exact (h.ss.wd_iso h (X.ss_iso.mpr (FRep.semisimple_of_dim_zero h0)) v).r.char
  | step X Y Z e hs ih =>
    obtain ⟨hx, hz⟩ := e.geometric h
    have hs' := hx.ss.wd_iso hx (X.ss_iso.mpr hs.semisimple) v
    have hss := h.ss.wd_iso (hx.ss.prod hz.ss) e.ss v
    rw [hss.r.char, (hx.ss.wd_prod hz.ss v).r.char,
      (hx.wd_SES h hz e v).r.char, WD.r_prod, FRep.char_prod, hs'.r.char, ih hz]

lemma cpure [GeoWeightPurity] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy] {w : ℤ} (h : X.Geometric) (hw : X.HasWeight ι w) :
    ((X.wd v).map ι.toRingHom).CPure (-w) := by
  have hp : (X.wd v).Pure (-(w : ℝ)) :=
    ((_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace h v).common fun Y hs hY => by
      rw [(h.hasWeight_iff ι w).mp hw Y hs hY]; push_cast; rfl).pure
  exact (hp.map _).cpure

lemma cross [ExactComparison] [GoodPrimeTheorem]
    {q : ℕ} [Fact q.Prime] (j : QpBar q ≃+* ℂ) {Y : FRep (QpBar q) (AbsGal F)}
    (hx : X.Geometric) (hsx : X.Simple) (hy : Y.Geometric) (hsy : Y.Simple)
    (ht : ∀ᶠ u : FinPlace F in cofinite, ι (X.aFrobTrace u) = j (Y.aFrobTrace u)) :
    ((X.wd v).map ι.toRingHom).cl = ((Y.wd v).map j.toRingHom).cl := by
  let e := (IsAlgClosed.lift (R := ℚ) (S := AlgClosure ℚ) (M := ℂ)).toRingHom
  let i := ι.symm.toRingHom.comp e
  let k := j.symm.toRingHom.comp e
  have h : X.SameTrace i Y k := by
    obtain ⟨_, _, hr⟩ := (GoodPrimeTheorem.simple hx hsx).field i
    apply degreeOne_le_cofinite
    filter_upwards [hr, ht] with u hu htu
    obtain ⟨s, h, -⟩ := hu i (fun _ _ => rfl)
    have him : i s.sum = X.aFrobTrace u := by
      rw [map_multiset_sum, h, FRep.aFrobRoots, FRep.sum_roots]
      rfl
    refine ⟨s.sum, him.symm, j.injective ?_⟩
    rw [← htu, ← him]
    simp [k, i]
  obtain ⟨D, hD, hD'⟩ := ExactComparison.compare
    hx hsx.semisimple hy hsy.semisimple h v
  rw [← (hD.map _).cl, ← (hD'.map _).cl, WD.cl_map, WD.cl_map,
    WD.Class.map_map, WD.cl_map, WD.cl_map, WD.Class.map_map]
  have : ι.toRingHom.comp i = j.toRingHom.comp k := by ext; simp [i, k]
  rw [this]

variable [Spine] [GeoWeightPurity] [GeoAPI] [LocalWDTheory] [WD.PureTheory]

theorem finFacts : FinFacts ι v where
  cross _ _ _ _ _ hx hs hy hys := cross ι v _ hx hs hy hys
  iso e h _ hx :=
    ((h.wd_iso (e.geometric_iff.mp h) e v).symm.map _).cl.trans hx
  zero := by
    unfold LocalActual
    rw [((FRep.wd_zero v).map _).cl]; simp
  prod h k R S hR hS := by
    unfold LocalActual at *
    rw [((h.wd_prod k v).map _).cl, WD.cl_map, WD.cl_prod, WD.Class.map_add_eq,
      ← WD.cl_map, ← WD.cl_map, hR, hS, Param.wd_add]
  semisimple X R h := by
    have hf : ((X.wd v).map ι.toRingHom).cl.Fss := by rw [h]; exact R.Fss_wd
    exact ((WD.fss_map_iff ..).mp ((WD.Fss_cl ..).mp hf)).ρ
  reduce X R w h hw hu hss := by
    refine toParam_eq (cpure ι v h hw) hu (fun g _ => ?_)
    rw [← actual_char hss, WD.r_map, WD.r_map, FRep.char_map, FRep.char_map,
      char_wd_ss v h]
  away X R w h hs hv hw hu hc := by
    have ht : ((X.wd v).map ι.toRingHom).toParam = R := by
      refine toParam_eq (cpure ι v h hw) hu (fun g hg => ?_)
      rw [WD.r_map, FRep.char_map, hc g hg, (h.loc v).localWD_char (by rwa [v.resChar_comp])]
      rfl
    have hf : ((X.wd v).map ι.toRingHom).Fss :=
      ((AwayTheorem.away h hs).fss v hv).map _
    rw [← ht]
    rw [LocalActual, WD.wd_toParam, hf.fss_eq]

public theorem finInputs : FinInputs where
  facts ι v := finFacts ι v

end

public theorem normInputs [PeriodRings] [LocalWDData] [LocalWDTheory] : NormInputs where
  param D s := WD.toParam_twist D s
  wd D P h s := by rw [Param.wd_twist, ← h, WD.cl_twist]
  good ι X w hg v hv := by
    dsimp only
    rw [normalizedWD, WD.toParam_twist]
    let D := (X.wd v).map ι.toRingHom
    let P := D.toParam.twist (w/2)
    have hu : P.Unramified := by
      dsimp only [P, D]
      rw [Param.unramified_twist, WD.unramified_toParam, WD.unramified_map]
      exact hg.wd_unramified hv
    refine ⟨hu, ?_⟩
    change P.roots ((ContinuousMonoidHom.inl _ _) ((frob _)⁻¹)) = _
    rw [← Param.roots_comp, hu.comp_inl]
    dsimp only [P, D]
    rw [Param.weilPart_twist, Param.roots_twist_frob, WD.weilPart_toParam, FRep.roots_toParam,
      WD.r_map, FRep.roots_map, hg.wd_roots_frob_inv hv, Multiset.map_map,
      LocalWeil.q_eq, FinPlace.resCard_comp, normalizedRoots, neg_div]
    rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity
