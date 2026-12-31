module

public import OAI.NumberTheory.Langlands.PolygonStatement
public import OAI.NumberTheory.Langlands.Labelled
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.ExteriorAPI
public import OAI.ArithmeticGeometry.Langlands.AvatarAPI.GlobalAPI

import OAI.NumberTheory.Langlands.FRep.Exterior
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.WDRes
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.ExteriorSpectra
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Spectral
import OAI.NumberTheory.Langlands.WDRoots
import OAI.NumberTheory.Langlands.PrimeDiv
import OAI.NumberTheory.Langlands.Numbers
import OAI.NumberTheory.Langlands.Extensions.Multiset.Operations
import OAI.NumberTheory.Langlands.CMMask
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.ImaginaryQuadratic
import OAI.ArithmeticGeometry.Langlands.SplitGenericBasic

/-!
# Newton–Hodge slope inequality

As in the manuscript, use integrality after twisting by characters.
We pass freely to larger base fields; no disjointness requirement is needed.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open ArithmeticGeometry.Langlands Extensions

set_option autoImplicit false

open WeilDegree Multiset
open scoped BigOperators

variable [PeriodRings] [LocalWDData]

/-- The integrality input of Theorem A at degree one. -/
@[expose] public def PositiveIntegral : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    (X : FRep (QpBar p) (AbsGal F)), X.Geometric → X.Effective →
      ∀ (v : FinPlace F) (g : LocalWeil v.Comp), deg g = 1 →
        ∀ x ∈ (X.wd v).r.roots g, IsIntegral ℤ x

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]


omit [PeriodRings] [LocalWDData] in
private lemma comp_slopes {W W' : Type}
    [Group W] [TopologicalSpace W] [WeilDegree W]
    [Group W'] [TopologicalSpace W'] [WeilDegree W']
    (P : QpBar p →+* QpBar ℓ)
    {g : W} {g' : W'} (hg : deg g = 1) (hg' : deg g' = 1)
    (D : WD (QpBar p) W)
    (f : W' →* W) (hf : Compatible f) :
    ((D.comp f hf).r.roots g').map (padSlope (q W') P) =
      (D.r.roots g).map (padSlope (q W) P) := by
  have eq : deg (f g') = deg (g ^ hf.d) := by rw [hf.deg_eq, deg_pow, hg', hg]
  change (D.r.roots (f g')).map (padSlope (q W') P) = _
  rw [common_measure D _ (fun _ _ ↦ padSlope_pow ..) eq, D.r.roots_pow, map_map]
  refine map_congr rfl fun x _ ↦ ?_
  rw [Function.comp_apply, hf.q_eq, Nat.cast_pow, padSlope_pow, padSlope, padSlope,
    Real.log_pow, mul_div_assoc']
  exact mul_div_mul_left _ _ (by exact_mod_cast hf.d_pos.ne')


variable [GeoAPI] [LocalWDTheory]
variable {F : Type} [Field F] [NumberField F]
  {X : FRep (QpBar p) (AbsGal F)} {v : FinPlace F}
  {g : LocalWeil v.Comp}

private lemma slopes_res (hx : X.Geometric)
    {K : Type} [Field K] [NumberField K]
    (i : ClosureHom F K) {w : FinPlace K} (hw : w.restrict i.base = v)
    (P : QpBar p →+* QpBar ℓ)
    {g' : LocalWeil w.Comp} (hg : deg g = 1) (hg' : deg g' = 1) :
    (X.galRes i).wdSlopes w g' P = X.wdSlopes v g P := by
  have vq : q (LocalWeil v.Comp) = v.q := v.resCard_comp
  have wq : q (LocalWeil w.Comp) = w.q := w.resCard_comp
  rw [FRep.wdSlopes, FRep.wdSlopes, (hx.wd_galRes i hw).r.roots, ← vq, ← wq]
  exact comp_slopes P hg hg' _ _ _

section
omit [GeoAPI]
private lemma card_slopes (hx : X.Geometric) (g : LocalWeil v.Comp)
    (P : QpBar p →+* QpBar ℓ) :
    (X.wdSlopes v g P).card = X.dim := by
  rw [FRep.wdSlopes, card_map, FRep.card_roots, hx.wd_dim]


omit [LocalWDTheory] in
private lemma slopes_exterior [LocalWDExteriorAPI] (hx : X.Geometric) (n : ℕ)
    (g : LocalWeil v.Comp) (P : QpBar p →+* QpBar ℓ) :
    (X.exterior n).wdSlopes v g P = (X.wdSlopes v g P).exteriorSum n := by
  rw [FRep.wdSlopes, FRep.wdSlopes, FRep.wd, FRep.loc_exterior,
    ((hx.loc v).localWD_exterior _).roots, FRep.roots_exterior]
  exact map_log_exterior _ (fun _ _ ↦ padSlope_mul _ _) (FRep.zero_notMem_roots _ _) _

private lemma slopes_tensor {Y : FRep (QpBar p) (AbsGal F)}
    (hx : X.Geometric) (hy : Y.Geometric)
    (g : LocalWeil v.Comp) (P : QpBar p →+* QpBar ℓ) :
    (X.tensor Y).wdSlopes v g P = (X.wdSlopes v g P).crossSum (Y.wdSlopes v g P) := by
  rw [FRep.wdSlopes, (hx.wd_tensor hy v).r.roots, WD.r_tensor, FRep.roots_tensor]
  exact map_log_tensor _ (fun _ _ ↦ padSlope_mul _ _) (FRep.zero_notMem_roots _ _)
    (FRep.zero_notMem_roots _ _)

private lemma slopes_line [AvatarAPI] (hx : X.Geometric) (hd : X.dim = 1)
    (hv : v.p.val = ℓ) (hg : deg g = 1) (P : QpBar p →+* QpBar ℓ) :
    X.wdSlopes v g P = {𝔼 τ ∈ v.labelFiber P, ((X.ht τ).sum : ℝ)} := by
  obtain ⟨x, ex⟩ := card_eq_one.mp
    (show ((X.wd v).r.roots g).card = 1 by rw [FRep.card_roots, hx.wd_dim, hd])

  have eq := (X.wd v).r.sum_roots g
  rw [ex, sum_singleton] at eq
  rw [FRep.wdSlopes, ex, map_singleton, eq, AvatarAPI.slope hx hd P v hv, hg, Int.cast_one, one_mul]

end

variable [AvatarAPI]

private lemma sum_slopes [LocalWDExteriorAPI] (hx : X.Geometric)
    (hv : v.p.val = ℓ) (hg : deg g = 1) (P : QpBar p →+* QpBar ℓ) :
    (X.wdSlopes v g P).sum = (X.fiberHT v P).sum := by
  have d : (X.exterior X.dim).dim = 1 := by rw [FRep.dim_exterior, Nat.choose_self]
  have e := slopes_line (hx.exterior _) d hv hg P
  have c : (X.wdSlopes v g P).exteriorSum X.dim = {(X.wdSlopes v g P).sum} := by
    rw [← card_slopes hx g P, exteriorSum_card]
  rw [slopes_exterior hx, c, singleton_inj] at e
  rw [e, FRep.fiberHT, sum_orderMean (fun _ _ ↦ by rw [card_map, hx.ht_card])]
  refine Finset.expect_congr rfl fun τ _ ↦ ?_
  rw [hx.ht_exterior, ← hx.ht_card τ, powersetCard_self, map_singleton, sum_singleton,
    Int.cast_multiset_sum]


open _root_.NumberField

variable [LabelledAPI]

private lemma minimum_split (hi : PositiveIntegral) (hx : X.Geometric)
    (hv : v.p.val = ℓ) (hg : deg g = 1) (P : QpBar p →+* QpBar ℓ)
    {M : Type} [Field M] [NumberField M] [IsCMField M]
    (j : M →+* F) (hs : (v.restrict j).Split) :
    ∀ s ∈ X.wdSlopes v g P, (𝔼 τ ∈ v.labelFiber P, ((X.ht τ).firstStat : ℝ)) ≤ s := by
  obtain ⟨τ₀, hτ₀⟩ := v.labelFiber_nonempty P hv
  obtain ⟨i⟩ := exists_padic_complex_equiv p
  let T (τ : F →+* QpBar p) := τ.comp j = τ₀.comp j
  have hT τ (hτ : τ ∈ v.labelFiber P) : T τ := by
    have h := FinPlace.comp_mem_labelFiber j hτ
    rw [hs.labelFiber_eq (by rw [v.p_restrict, hv]) (FinPlace.comp_mem_labelFiber j hτ₀)] at h
    exact Finset.mem_singleton.mp h
  let b τ := -(X.ht τ).firstStat
  obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
  obtain ⟨k, ⟨w, hk⟩, ek, lk⟩ := exists_labelBalanced_mask i.toRingHom T b
    (fun τ σ h ↦ by unfold T; rw [h.eq_comp_cm j])
    (fun τ σ h ↦ by unfold b; rw [LabelledAPI.descent hx h])
    (fun τ h h' ↦ embConj_comp_ne _ _ _ ((show _ = _ from h').trans (Eq.symm h))) B
  obtain ⟨Y, hy, hd, ht⟩ := AvatarAPI.exists_line hk

  have eff : (X.tensor Y).Effective := by
    intro τ a ha
    rw [hx.ht_tensor hy, ht] at ha
    simp only [mem_bind, mem_map, mem_singleton] at ha
    obtain ⟨x, hx', _, rfl, rfl⟩ := ha
    have lb : b τ ≤ k τ := by
      by_cases h : T τ
      · exact (ek τ h).ge
      · exact (hB (Set.mem_range_self τ)).trans (lk τ h).le
    exact neg_le_iff_add_nonneg'.mp ((neg_le_neg (firstStat_le hx')).trans lb)
  let u := 𝔼 τ ∈ v.labelFiber P, ((X.ht τ).firstStat : ℝ)
  have em : Y.wdSlopes v g P = {-u} := by
    rw [slopes_line hy hd hv hg P]
    unfold u
    rw [← Finset.expect_neg_distrib]
    congr 1
    refine Finset.expect_congr rfl fun τ hτ ↦ ?_
    rw [ht, sum_singleton, ek τ (hT τ hτ)]
    exact Int.cast_neg _
  intro s hs
  have h : s + -u ∈ (X.tensor Y).wdSlopes v g P := by
    rw [slopes_tensor hx hy, em, crossSum_singleton]
    exact mem_map_of_mem _ hs
  obtain ⟨x, hx', e⟩ := mem_map.mp h
  have n := padSlope_nonneg_of_integer v P (hi _ (hx.tensor hy) eff v g hg x hx')
  exact sub_nonneg.mp (by rw [sub_eq_add_neg]; exact n.trans_eq e)



private lemma minimum (hi : PositiveIntegral) (hx : X.Geometric)
    (hv : v.p.val = ℓ) (hg : deg g = 1) (P : QpBar p →+* QpBar ℓ) :
    ∀ s ∈ X.wdSlopes v g P, (𝔼 τ ∈ v.labelFiber P, ((X.ht τ).firstStat : ℝ)) ≤ s := by
  subst ℓ
  obtain ⟨M, _, _, hM, -⟩ := exists_split_imaginary_quadratic v.p.val
    (⊥ : IntermediateField ℚ (AlgClosure ℚ))
  have : NumberField M := {}
  have hsp : CompletelySplit M v.p := completelySplit_iff_embeds.mpr hM
  obtain ⟨K, _, _, -, ⟨i⟩, ⟨j⟩⟩ := exists_galois_enlargement F M
  let f := ClosureHom.of i
  obtain ⟨w, hw⟩ := FinPlace.restrict_surjective f.base v
  have wp : w.p = v.p := (w.p_restrict _).symm.trans (congrArg FinPlace.p hw)
  rw [← slopes_res hx f hw P hg (deg_frob _)]
  intro s hs
  have h := minimum_split hi (hx.galRes f) (congrArg Subtype.val wp) (deg_frob _) P j
    (hsp.split ((w.p_restrict _).trans wp)) s hs
  rw [← v.expect_labelFiber_comp_restrict P f.base w hw]
  simpa only [hx.ht_galRes] using h


public theorem newton [LocalWDExteriorAPI] (hi : PositiveIntegral) (hx : X.Geometric)
    (hv : v.p.val = ℓ) (hg : deg g = 1) (P : QpBar p →+* QpBar ℓ) :
    (X.wdSlopes v g P).MajorizedBy (X.fiberHT v P) := by
  refine MajorizedBy.of_low (by rw [card_slopes hx, FRep.fiberHT, card_orderMean])
    (sum_slopes hx hv hg P) ?_
  intro k hk
  have hm : (X.wdSlopes v g P).lowSum k ∈ (X.exterior k).wdSlopes v g P := by
    rw [slopes_exterior hx]
    exact lowSum_mem hk
  rw [card_slopes hx] at hk
  rw [FRep.fiberHT, lowSum_orderMean (fun _ _ ↦ by rw [card_map, hx.ht_card])]
  refine le_of_eq_of_le ?_ (minimum hi (hx.exterior k) hv hg P _ hm)
  refine Finset.expect_congr rfl fun τ _ ↦ ?_
  have h : ((X.exterior k).ht τ).firstStat = (X.ht τ).lowSum k := by
    rw [hx.ht_exterior]
    exact firstStat_exteriorSum (by rwa [hx.ht_card])
  rw [h]
  exact lowSum_map (Int.castAddHom ℝ) Int.cast_mono _ _



omit [AvatarAPI] [LabelledAPI]

private lemma bounded_elsewhere (hi : PositiveIntegral) (hx : X.Geometric)
    (hv : v.p.val ≠ ℓ) (hg : deg g = 1) (P : QpBar p →+* QpBar ℓ)
    {x} (h : x ∈ (X.wd v).r.roots g) : ‖P x‖ ≤ 1 := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun τ ↦ -(X.ht τ).firstStat).bddAbove
  have eff : (X.tate b).Effective := by
    intro τ z hz
    rw [hx.ht_tate] at hz
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
    exact neg_le_iff_add_nonneg'.mp
      ((neg_le_neg (firstStat_le hy)).trans (hb (Set.mem_range_self τ)))
  have eq : q (LocalWeil v.Comp) = v.q := v.resCard_comp
  have i : IsIntegral ℤ ((v.q : QpBar p) ^ b * x) := by
    apply hi _ (hx.tate b) eff v g hg
    rw [(hx.wd_tate b v).r.roots, WD.r_tate, FRep.roots_tateWeil, hg, one_mul, eq]
    exact mem_map_of_mem _ h
  have n : ‖P ((v.q : QpBar p) ^ b * x)‖ ≤ 1 :=
    norm_le_one_of_integer (i.map P.toIntAlgHom)
  rwa [map_mul, map_zpow₀, map_natCast, norm_mul, norm_zpow, v.q_eq,
    Nat.cast_pow, norm_pow, norm_primeCast_of_ne hv.symm, one_pow, one_zpow, one_mul] at n


public lemma unit_elsewhere (hi : PositiveIntegral) (hx : X.Geometric)
    (hv : v.p.val ≠ ℓ) (hg : deg g = 1) (P : QpBar p →+* QpBar ℓ)
    {x} (h : x ∈ (X.wd v).r.roots g) : ‖P x‖ = 1 := by
  refine (bounded_elsewhere hi hx hv hg P h).antisymm ?_
  have n : ‖P x⁻¹‖ ≤ 1 := by
    apply bounded_elsewhere hi hx.dual hv hg P
    rw [(hx.wd_dual v).r.roots, WD.r_dual, FRep.roots_dual]
    exact mem_map_of_mem _ h
  have hp : 0 < ‖P x‖ := norm_pos_iff.mpr ((map_ne_zero _).mpr (by
    rintro rfl
    exact (X.wd v).r.zero_notMem_roots g h))
  rwa [map_inv₀, norm_inv, inv_le_one₀ hp] at n

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

