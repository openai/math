module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.ThetaSystem
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.ThetaSpec
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Cayley
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rational
import OAI.NumberTheory.Transcendence.Geo.An.IFT

/-!
# Finite theta maps: immersion, properness, modular transforms

To get global holomorphic identities from point-dependent choices
of reductions and their transformation laws, test at points generic
for a countable collection of identities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaSpace

open Filter Topology Matrix
open scoped Matrix.Norms.Elementwise

variable {g : ℕ}

open Analytic AlgebraicGeometry.PSpace MixedTate.Jets

variable {τ : Mat g}

/-- Points generic for countably many analytic identities are dense in
Siegel space, even locally in a fixed compactum. -/
lemma generic (h : IsSiegel τ) {ι : Type} [Countable ι] (f : ι → Mat g → ℂ)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) {z | IsSiegel z}) :
    ∃ K : Set (Mat g), IsCompact K ∧ (∀ z ∈ K, IsSiegel z) ∧
      ∃ᶠ z in 𝓝 τ, z ∈ K ∧ ∀ i, f i z = 0 → ∀ w, IsSiegel w → f i w = 0 := by
  let S := {z : Mat g | IsSiegel z}
  obtain ⟨d,⟨p⟩⟩ : ∃ d, Nonempty (Param S d) := by
    have hs : S.Nonempty := ⟨τ,h⟩
    rw [show S = loc (full g) from (loc_full _).symm] at hs ⊢
    exact loc_param hs
  have : BaireSpace p.U := p.isOpen.baireSpace
  let J := {i // ∃ w, IsSiegel w ∧ f i w ≠ 0}
  have ha (i) : AnalyticOnNhd ℂ (f i ∘ p.param) p.U :=
    fun x hx => (hf i _ (p.left _ hx).1).comp (p.analytic _ hx)
  have hd : Dense (⋂ i : J, {x : p.U | f i.val (p.param x) ≠ 0}) := by
    refine dense_iInter_of_isOpen (fun i =>
      isOpen_ne_fun (ha i.val).continuousOn.domRestrict continuous_const) (fun i x => ?_)
    rw [mem_closure_iff_frequently]
    by_contra hn
    have hz : f i.val ∘ p.param =ᶠ[𝓝 x.val] fun _ => 0 := by
      rw [← p.isOpen.nhdsWithin_eq x.property, ← map_nhds_subtype_val x, EventuallyEq, eventually_map]
      exact (not_frequently.mp hn).mono (fun _ h => not_not.mp h)
    obtain ⟨w,hw,hne⟩ := i.property
    obtain ⟨hu,he⟩ := p.right w hw
    have e := (ha i.val).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      p.isConnected.isPreconnected x.property hz hu
    exact hne (by simpa [he] using e)
  let x : p.U := ⟨p.inv τ,(p.right _ h).1⟩
  have hp : Tendsto (fun x : p.U => p.param x.val) (𝓝 x) (𝓝 τ) := by
    have hp := p.analytic.continuousOn.domRestrict.tendsto x
    have he : p.U.domRestrict p.param x = τ := (p.right _ h).2
    rw [he] at hp
    exact hp
  have : LocallyCompactSpace p.U := p.isOpen.locallyCompactSpace
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  refine ⟨_, hK.image p.analytic.continuousOn.domRestrict,
    by rintro _ ⟨y,_,rfl⟩; exact (p.left _ y.property).1,
    Frequently.filter_mono ?_ hp⟩
  rw [frequently_map]
  exact ((mem_closure_iff_frequently.mp (hd x)).and_eventually hx).mono fun y hy =>
    ⟨⟨y,hy.2,rfl⟩, fun i hi w hw => by
      by_contra hn
      exact (Set.mem_iInter.mp hy.1 ⟨i,w,hw,hn⟩) hi⟩

variable [BasisBounds.{0}]

namespace Grid

variable (G : Grid g)

abbrev map := thetaMap G.χ

lemma rep (h : IsSiegel τ) : Rep (G.map τ) (G.val τ) := CP.rep_proj (G.val_ne h)

lemma an (h : IsSiegel τ) : AnalyticAt ℂ G.val τ :=
  .pi fun _ => h.analyticAt_θ₀ _

lemma hol (h : IsSiegel τ) : HolAt G.map τ :=
  (CP.regAt_proj (G.val_ne h)).comp (holAt_of_analyticAt (G.an h))

lemma good_map (h : IsSiegel τ) : G.map τ ∈ thetaGood G.blocks := by
  intro B hB
  obtain ⟨i,hi,hn⟩ := G.good h B hB
  exact ⟨i,hi,(G.rep h).inChart_iff.mpr (isUnit_iff_ne_zero.mpr hn)⟩

lemma point_finite (h : IsSiegel τ) :
    (Set.range fun P : Gamma g => G.map (P.act τ)).Finite := by
  have hK := finite_reductions (isCompact_singleton (x := τ)) (by simpa using h)
  refine (hK.image2 (fun P L => CP.proj (G.app L (G.val (P.act τ)))) (Set.finite_univ)).subset ?_
  rintro _ ⟨P,rfl⟩
  obtain ⟨Q,hq,hr⟩ := (P.siegel h).reduce
  obtain ⟨L,_,s,hs,e⟩ := (G.linked_of_good (P.siegel h) hq).symm.rep
  refine ⟨P*Q, ⟨τ,rfl,by rwa [P.mul_act Q h]⟩, L, Set.mem_univ _, ?_⟩
  beta_reduce
  rw [P.mul_act Q h, e]
  exact CP.proj_of_rep (CP.rep_smul (G.rep (P.siegel h)) hs)

local instance : Countable (Gamma g) :=
  Subtype.val_injective.countable (β := Idx g → Idx g → ℤ)

lemma orbit :
    (Set.range fun (P : Gamma g) (z : {z // IsSiegel z}) => G.map (P.act z.val)).Finite := by
  cases isEmpty_or_nonempty {z : Mat g // IsSiegel z} with
  | inl _ => exact Set.toFinite _
  | inr h =>
    obtain ⟨τ,h⟩ := h.some
    let f (P : Gamma g) (z) := G.val (P.act z)
    have hf (P : Gamma g) (i) {z} (hz : IsSiegel z) : AnalyticAt ℂ (fun t => f P t i) z :=
      ((P.siegel hz).analyticAt_θ₀ i.val).comp (P.analytic hz)
    obtain ⟨_,_,hK,hg⟩ := generic h (fun (P,Q,i,j) z =>
      f P z i * f Q z j - f P z j * f Q z i) (fun (_,_,_,_) _ hz =>
      ((hf _ _ hz).mul (hf _ _ hz)).sub ((hf _ _ hz).mul (hf _ _ hz)))
    obtain ⟨z,hz,hgen⟩ := hg.exists
    have hs := hK _ hz
    refine Set.Finite.of_finite_image (f := fun F => F ⟨z,hs⟩) ?_ ?_
    · rw [← Set.range_comp]
      exact G.point_finite hs
    rintro _ ⟨P,rfl⟩ _ ⟨Q,rfl⟩ e
    funext w
    refine ((G.rep (P.siegel w.property)).eq_iff_cross (G.rep (Q.siegel w.property))).mpr
      (fun i j => sub_eq_zero.mp (hgen (P,Q,i,j) ?_ _ w.property))
    exact sub_eq_zero.mpr (((G.rep (P.siegel hs)).eq_iff_cross (G.rep (Q.siegel hs))).mp e i j)

lemma branch (h : IsSiegel τ) :
    ∃ (P : Gamma g) (L : G.Op), Reduced (P.act τ) ∧ G.app L (G.val τ) ≠ 0 ∧
      (∀ w, IsSiegel w → G.app L (G.val w) ≠ 0 →
        CP.proj (G.app L (G.val w)) = G.map (P.act w)) := by
  let u (L : G.Op) (z) := G.app L (G.val z)
  have ha (L : G.Op) (i) {z} (hz : IsSiegel z) : AnalyticAt ℂ (fun t => u L t i) z :=
    analyticAt_const.mul (hz.analyticAt_θ₀ _)
  let v (P : Gamma g) (z) := G.val (P.act z)
  have hb (P : Gamma g) (i) {z} (hz : IsSiegel z) : AnalyticAt ℂ (fun t => v P t i) z :=
    ((P.siegel hz).analyticAt_θ₀ i.val).comp (P.analytic hz)
  obtain ⟨K,hK,hk,hgen⟩ := generic h (fun (L,P,i,j) z =>
    u L z i * v P z j - u L z j * v P z i) (fun (_,_,_,_) _ hz =>
    ((ha _ _ hz).mul (hb _ _ hz)).sub ((ha _ _ hz).mul (hb _ _ hz)))
  obtain ⟨d,_,hd⟩ := compact_orbit_height hK hk
  let C := {w : Mat g | Reduced w ∧ ht w ≤ d}
  let S := {P : Gamma g | ∃ z ∈ K, Reduced (P.act z)}
  have : Finite S := finite_reductions hK hk
  have hred : ∀ᶠ z in 𝓝 τ, ∀ P : S, P.val.act z ∈ C → Reduced (P.val.act τ) := by
    refine eventually_all.mpr (fun P => ?_)
    by_cases hd : P.val.act τ ∈ C
    · exact .of_forall fun _ _ => hd.1
    · have hc : IsClosed C := (compact_reduced d).isClosed
      exact ((P.val.analytic h).continuousAt.eventually
        (hc.isOpen_compl.eventually_mem hd)).mono fun _ h hz => (h hz).elim
  have hn : ∀ᶠ z in 𝓝 τ, ∀ L, ‖u L z‖ = ‖G.val z‖ → u L τ ≠ 0 := by
    refine eventually_all.mpr (fun L => ?_)
    by_cases hl : u L τ = 0
    · have he : ‖u L τ‖ ≠ ‖G.val τ‖ := by symm; simp [hl, G.val_ne h]
      have hv := (G.an h).continuousAt
      exact ((((G.app L).continuous.continuousAt.comp hv).norm.prodMk_nhds hv.norm).eventually
        (isOpen_ne_fun continuous_fst continuous_snd |>.eventually_mem he)).mono fun _ h hz => (h hz).elim
    · exact .of_forall fun _ _ => hl
  obtain ⟨z,⟨hz,hg⟩,hr',hn'⟩ := (hgen.and_eventually (hred.and hn)).exists
  obtain ⟨P,hp,hr⟩ := (hk _ hz).reduce
  obtain ⟨L,hl,s,_,he⟩ := (G.linked_of_good (hk _ hz) hp).rep
  refine ⟨P,L,hr' ⟨P,z,hz,hr⟩ ⟨hr,hd _ hz _⟩, hn' L hl, fun w hw hne => ?_⟩
  refine ((CP.rep_proj hne).eq_iff_cross (G.rep (P.siegel hw))).mpr
    (fun i j => sub_eq_zero.mp (hg (L,P,i,j) ?_ w hw))
  dsimp only [u,v]
  rw [he]
  simp; ring

abbrev F (g : ℕ) := Fin g → Fin g → ℂ

def skew (g : ℕ) : Mat g →L[ℂ] F g := LinearMap.toContinuousLinearMap
    { toFun := fun z => zᵀ-z
      map_add' := by intro x y; change ((x+y)ᵀ-(x+y) : Mat g) = (xᵀ-x)+(yᵀ-y); simp; abel
      map_smul' := by intro a x; change ((a • x)ᵀ-a • x : Mat g) = a • (xᵀ-x); simp [smul_sub] }

lemma reduced_immersion (hr : Reduced τ) :
    HolImmersionAt (fun z => (G.map z, skew g z)) τ := by
  have h := hr.siegel
  obtain ⟨b,hb⟩ := Function.ne_iff.mp (G.val_ne h)
  have hc := (G.rep h).inChart_iff.mpr (isUnit_iff_ne_zero.mpr hb)
  let sk := skew g
  have hn : HolAt (fun p : CP G.I × F g => (normVec b p.1, p.2)) (G.map τ, sk τ) :=
    ((CP.regAt_normVec hc).comp (f := Prod.fst) (x := (G.map τ, sk τ)) regAt_fst).prodMk regAt_snd
  have hm : HolAt (fun z => (G.map z, sk z)) τ :=
    (G.hol h).prodMk (holAt_of_analyticAt (sk.analyticAt _))
  refine HolImmersionAt.of_comp (f := fun z => (G.map z, sk z)) hn hm
    (HolImmersionAt.of_fderiv_injective (hn.comp (f := fun z => (G.map z, sk z)) hm) ?_)
  let r (i : G.I) z := G.val z i / G.val z b
  have ha (i : G.I) : AnalyticAt ℂ (fun z => G.val z i) τ := h.analyticAt_θ₀ _
  have he : (fun z => (normVec b (G.map z), sk z)) =ᶠ[𝓝 τ]
      (fun z => ((fun i => r i z), sk z)) := by
    filter_upwards [(ha b).continuousAt.eventually_ne hb] with z hz
    have hrep : Rep (G.map z) (G.val z) := CP.rep_proj (fun e => hz (congrFun e b))
    exact Prod.ext (funext fun i => (eq_div_iff hz).mpr ((mul_comm ..).trans
      (hrep.mul_normVec (hrep.inChart_iff.mpr (isUnit_iff_ne_zero.mpr hz)) i))) rfl
  have hd (i) : HasFDerivAt (r i) (fderiv ℂ (r i) τ) τ := ((ha i).div (ha b) hb).differentiableAt.hasFDerivAt
  change Function.Injective (fderiv ℂ (fun z => (normVec b (G.map z), sk z)) τ)
  erw [he.fderiv_eq, ((hasFDerivAt_pi.mpr hd).prodMk sk.hasFDerivAt).fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv' : v.IsSymm := sub_eq_zero.mp (congrArg Prod.snd hv)
  let D (i) := fderiv ℂ (fun z => G.val z i) τ v
  have ht (i) : D i = D b / G.val τ b * G.val τ i := by
    have h0 : fderiv ℂ (r i) τ v = 0 := congrFun (congrArg Prod.fst hv) i
    have he := fderiv_ratio_mul (ha i) (ha b) hb v
    rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, mul_comm (D b)]
    exact sub_eq_zero.mp (he.symm.trans (mul_eq_zero_of_right _ h0))
  exact readable.detect G.read (reduced_control hr) hv' _
    (fun i => ht ⟨_,G.samples i⟩)

omit [BasisBounds.{0}] in
lemma dom_immersion {D : Loc g} (x : Dom D) : HolImmersionAt Subtype.val x := by
  classical
  obtain ⟨_,⟨p⟩⟩ := loc_param ⟨_,x.property⟩
  obtain ⟨r,hr,he⟩ := (p.charted (fun _ h => h.1)).retract x.property.1 x.property
  let R z := if r z ∈ loc D then r z else x.val
  have hR z : R z ∈ loc D := by unfold R; split; assumption; exact x.property
  refine ⟨regAt_subtype_val, _, ((holAt_of_analyticAt hr).congr
    (he.mono (fun z h => show r z = R z by simp [R,h.1]))).subtype_mk hR, ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto x).eventually he] with y h
  exact Subtype.ext (show R y.val = _ from (ite_eq_left h.1).trans (h.2 y.property))

lemma immersion {D : Loc g} (x : Dom D) : HolImmersionAt (fun y => G.map y.val) x := by
  have hx := x.property.1
  obtain ⟨P,L,hr,hn,he⟩ := G.branch hx
  let m (y : Dom D) := P.act y.val
  have hm : HolImmersionAt m x := by
    refine HolImmersionAt.of_comp (f := m) (holAt_of_analyticAt (P⁻¹.analytic hr.siegel))
      ((holAt_of_analyticAt (P.analytic hx)).comp regAt_subtype_val) ((dom_immersion x).congr ?_)
    exact .of_forall fun y => by simp [m, ← P.mul_act P⁻¹ y.property.1]
  let q (y : Dom D) := G.map y.val
  have hq : HolAt q x := (G.hol hx).comp regAt_subtype_val
  obtain ⟨v,hv,heq,hrep⟩ := CP.exists_regAt_rep (p := id) (t := q x) (k := .hol) regAt_id (G.rep hx)
  let f w := G.app L (v w)
  have hf : HolAt f (q x) := (holAt_of_analyticAt ((G.app L).analyticAt _)).comp hv
  have hn' : f (q x) ≠ 0 := by unfold f; rwa [heq]
  let post w := (CP.proj (f w), (0 : F g))
  have hp : HolAt post (q x) := ((CP.regAt_proj hn').comp hf).prodMk regAt_const
  refine HolImmersionAt.of_comp (f := q) hp hq (((G.reduced_immersion hr).comp (f := m) hm).congr ?_)
  filter_upwards [hq.continuousAt.eventually hrep,
    (hf.comp (f := q) hq).continuousAt.eventually_ne hn'] with y hy hn
  obtain ⟨s,hs⟩ := hy.exists_unit_smul (G.rep y.property.1)
  have eq : (s : ℂ) • f (q y) = G.app L (G.val y.val) := by unfold f; rw [← map_smul]; exact congrArg _ hs
  have hv' := CP.rep_smul (CP.rep_proj hn) s.ne_zero
  change Rep _ ((s : ℂ) • f (q y)) at hv'
  rw [eq] at hv'
  refine Prod.ext ((he _ y.property.1 (CP.rep_ne_zero hv')).symm.trans (CP.proj_of_rep hv')) ?_
  exact sub_eq_zero.mpr (P.siegel y.property.1).1

lemma proper (K : Set (CP G.I)) (hk : K ⊆ thetaGood G.blocks) (hK : IsCompact K) :
    ∃ L : Set (Mat g), (∀ z ∈ L, IsSiegel z) ∧ IsCompact L ∧
      ∀ τ, IsSiegel τ → G.map τ ∈ K → ∃ γ : Gamma g, γ.act τ ∈ L := by
  have hb (B : G.blocks) :
      ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ K, ∀ v, Rep x v → ∃ i ∈ B.val, δ * ‖v‖ ≤ ‖v i‖ := by
    refine hK.eventually_forall_of_forall_eventually (fun x hx => ?_)
    obtain ⟨i,hi,h⟩ := hk hx B.val B.property
    have ha : ContinuousAt (fun z : ℝ × CP G.I => z.1 * ‖normVec i z.2‖) (0,x) :=
      continuousAt_fst.mul (((CP.regAt_normVec (k := .hol) h).continuousAt.comp
        (f := Prod.snd) (x := ((0:ℝ), x)) continuousAt_snd).norm)
    have hc : ∀ᶠ z : ℝ × CP G.I in 𝓝 (0,x), z.1 * ‖normVec i z.2‖ < 1 :=
      ha.eventually (gt_mem_nhds (by simp))
    filter_upwards [hc, continuousAt_snd.eventually (CP.eventually_inChart h)]
      with z hz h v hv
    refine ⟨i,hi,?_⟩
    calc
      _ = ‖v i‖ * (z.1 * ‖normVec i z.2‖) := by rw [mul_left_comm, ← norm_smul, hv.smul_normVec h]
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hz.le
  obtain ⟨δ,hb,hδ⟩ := (((eventually_all.mpr hb).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨d,hd⟩ := G.height δ hδ
  refine ⟨_,fun _ h => h.1.siegel,compact_reduced d,fun τ h hx => ?_⟩
  obtain ⟨P,hp,hr⟩ := h.reduce
  have hτ : G.Balance (G.val τ) δ := fun B hB => hb ⟨B,hB⟩ _ hx _ (G.rep h)
  exact ⟨P,hr,hd hr (hτ.linked (G.linked_of_good h hp))⟩

end Grid

end OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaSpace
