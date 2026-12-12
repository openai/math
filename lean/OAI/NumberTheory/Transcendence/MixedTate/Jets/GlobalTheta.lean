module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.GlobalSeed
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.ThetaSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.BorelSpec
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.DomainAPI
import OAI.NumberTheory.Transcendence.Geo.Theta.Descent
import OAI.NumberTheory.Transcendence.Geo.An.IFT
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom

/-!
# Thetas give models; the intrinsic value field

A finite tuple of theta coordinates gives a seed at sufficiently
fine levels, yielding models there. For *any* model, the theta
map is regular (after level refinement) by the punctured-disc
criterion. Thus value fields coincide.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets
open AlgebraicGeometry Analytic Exponential.Siegel
open CategoryTheory Function Filter Topology
open scoped Matrix.Norms.Elementwise

local notation "k" => (qbar : Type)
local notation "IF" => IntermediateField k ℂ
namespace Global
variable {X Y Z : Var}


variable {g : ℕ} {D : Loc g} {Γ : Level D}
variable {u : Dom D → pts X}


lemma dom_param {d} (P : Param (loc D) d) :
    ConnectedSpace (Dom D) ∧ ∀ z : Dom D, HasDim z d ∧ HolImmersionAt Subtype.val z := by
  let e : P.U ≃ₜ Dom D :=
    { toFun := fun x => ⟨P.param x, (P.left _ x.2).1⟩
      invFun := fun z => ⟨P.inv z, (P.right _ z.2).1⟩
      left_inv := fun x => Subtype.ext (P.left _ x.2).2
      right_inv := fun z => Subtype.ext (P.right _ z.2).2
      continuous_toFun := P.analytic.continuousOn.domRestrict.subtype_mk _
      continuous_invFun := P.continuousInv.domRestrict.subtype_mk _ }
  have : ConnectedSpace P.U := Subtype.connectedSpace P.isConnected
  refine ⟨e.surjective.connectedSpace e.continuous, fun z => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective z
  have h := P.isOpen.mem_nhds x.2
  have imm : HolImmersionAt (Subtype.val ∘ e) x := by
    have w := HolImmersionAt.of_fderiv_injective (holAt_of_analyticAt (P.analytic _ x.2)) (P.immersive _ x.2)
    exact w.comp (HolIsoAt.subtype_val (p := x) h).holImmersionAt
  have iso : HolIsoAt e x := .of_map_nhds
    (.of_comp regAt_subtype_val (regAt_subtype.mpr imm.holAt) imm) (e.map_nhds_eq x).ge
  refine ⟨iso.hasDim_iff.mp ((hasDim_subtype h).mpr ?_), iso.holImmersionAt_comp_iff.mp imm⟩
  simpa using pureDim_model (Fin d → ℂ) x.1

section Domain

variable [SliceThetaUniform]

lemma dom_connected (he : (loc D).Nonempty) : ConnectedSpace (Dom D) :=
  let ⟨_,⟨P⟩,_⟩ := SliceThetaUniform.slice D he
  (dom_param P).1

lemma dom_manifold (D : Loc g) : CManifold (Dom D) :=
  ⟨fun z =>
    let ⟨_,⟨P⟩,_⟩ := SliceThetaUniform.slice D ⟨_,z.2⟩
    ⟨_, ((dom_param P).2 z).1⟩⟩

lemma dom_imm {E : Loc g} (h : loc D ⊆ loc E) (z : Dom D) :
    HolImmersionAt (Set.inclusion h) z :=
  let ⟨_,⟨P⟩,_⟩ := SliceThetaUniform.slice D ⟨_,z.2⟩
  .of_comp regAt_subtype_val (regAt_subtype.mpr regAt_subtype_val) ((dom_param P).2 z).2

end Domain

open PSpace

variable {ι : Type} [Finite ι] [Nonempty ι]
  {ch : ι → TChar g} {blocks : Set (Set ι)}

def theta (ch : ι → TChar g) (z : Dom D) : pts (PVar ι) := cp.symm (thetaMap ch z.1)
lemma cp_theta (ch : ι → TChar g) (z : Dom D) : cp (theta ch z) = thetaMap ch z.1 :=
  cp.apply_symm_apply _

lemma bot_mem (z : ℂ) : z ∈ (⊥ : IF) ↔ z ∈ qbar := by
  rw [IntermediateField.mem_bot]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.2, fun h => ⟨⟨_,h⟩,rfl⟩⟩

lemma cm_arith [CMArithmetic] (z : Dom D) (hz : IsCMPoint z.1) : IsArithmetic z.1 :=
  let ⟨E,_,_,_,h⟩ := hz
  CMArithmetic.arithmetic E z.2.1 h

section Values

variable (h : ThetaSystem ch blocks)
include h

lemma theta_imm (z : Dom D) : HolImmersionAt (theta ch) z :=
  (cp_symm_iso _).holImmersionAt.comp (h.immersion _)

lemma theta_rep (z : Dom D) : Rep (cp (theta ch z)) (thetaCoords ch z.1) := by
  rw [cp_theta]
  exact h.rep z.2.1

lemma theta_chart (z : Dom D) (i) :
    InChart (cp (theta ch z)) i ↔ θ₀ (ch i) z.1 ≠ 0 :=
  (theta_rep h z).inChart_iff.trans isUnit_iff_ne_zero

lemma theta_ratio {z : Dom D} {i} (hi : InChart (cp (theta ch z)) i) (j) :
    normVec i (cp (theta ch z)) j = θ₀ (ch j) z.1 / θ₀ (ch i) z.1 := by
  rw [eq_div_iff ((theta_chart h ..).mp hi), mul_comm]
  exact (theta_rep h z).mul_normVec hi _

lemma theta_arith {z : Dom D} (hz : IsArithmetic z.1) : Arith (theta ch z) := by
  obtain ⟨i,hi⟩ := exists_inChart (cp (theta ch z))
  rw [arith_iff_vf]
  exact cp_vf_le hi.rep (fun j => by rw [theta_ratio h hi, bot_mem]; exact hz ..)

lemma theta_mem (z : Dom D) (i j) : θ₀ (ch j) z.1 / θ₀ (ch i) z.1 ∈ vf (theta ch z) := by
  by_cases hz : θ₀ (ch i) z.1 = 0
  · rw [hz, div_zero]; exact zero_mem _
  have hi := (theta_chart h z _).mpr hz
  rw [← theta_ratio h hi]
  exact normVec_mem hi j

open Theta.Descent IntermediateField
open scoped Cardinal

lemma theta_height [SliceThetaUniform] [CMDensity] [CMArithmetic] (z : Dom D) :
    Order.height (theta ch z).1.support ≤ cdim z := by
  obtain ⟨d,⟨P⟩,_,H⟩ := SliceThetaUniform.slice D ⟨_,z.2⟩
  rw [height_vf, ((dom_param P).2 z).1.cdim_eq, Cardinal.toENat_le_natCast, ← bot_relDegree]
  obtain ⟨i,hi⟩ := exists_inChart (cp (theta ch z))
  let a := normVec i (cp (theta ch z))
  have le : vf (theta ch z) ≤ (adjoin k (Set.range a)).acl :=
    cp_vf_le hi.rep fun j => le_acl _ (subset_adjoin _ _ ⟨_,rfl⟩)
  apply (relDegree_mono le).trans
  rw [relDegree_acl, bot_relDegree, trdeg_adjoin_eq_cRk]
  by_contra! lt
  obtain ⟨v,ai,hv⟩ := exists_ai_of_le_cRk (I := Option (Fin d)) (s := Set.range a)
    (F := k) (by simpa using Order.succ_le_of_lt lt)
  choose j hj using hv
  obtain ⟨p,hp,H⟩ := H (fun m => ch (j m)) (fun _ => ch i)
  obtain ⟨Q,hQ⟩ := exists_project_ne_zero hp
  rw [show v = ratios (fun m => ch (j m)) (ch i) z.1 from
    funext fun m => (hj m).symm.trans (theta_ratio h hi _)] at ai
  exact hQ (ai.eq_zero_of_aeval_eq_zero _ (works_slice Q D _ _ p (fun τ hτ e => H τ hτ (fun _ => e))
    _ z.2 ((theta_chart h ..).mp hi)))

end Values

lemma shrink (h : ThetaSystem ch blocks) (hΓ : GoodLevel D Γ) :
    ∃ Δ : Level D, Δ ≤ Γ ∧ Δ.relIndex Γ ≠ 0 ∧ (Δ.subgroupOf Γ).Normal ∧
      ∀ e ∈ Δ, theta ch ∘ e = theta ch := by
  let H : Level D :=
    { carrier := {e | theta ch ∘ e = theta ch}
      one_mem' := rfl
      mul_mem' := by
        intro a b ha hb
        exact funext fun z => (congrFun ha (b z)).trans (congrFun hb z)
      inv_mem' := by
        intro e he
        exact funext fun z => (congrFun he (e.symm z)).symm.trans (congrArg (theta ch) (e.right_inv z)) }
  let G := fullLevel D
  have : Finite (G ⧸ H.subgroupOf G) := by
    let f := fun e : G => theta ch ∘ e.1
    have hf : Set.Finite (Set.range f) := by
      refine (h.orbit.image (fun r => fun z : Dom D => cp.symm (r ⟨z.1,z.2.1⟩))).subset ?_
      rintro _ ⟨⟨e,γ,w⟩,rfl⟩
      exact ⟨_,⟨γ,rfl⟩,funext fun z => congrArg (cp.symm ∘ thetaMap ch) (w z).symm⟩
    have := hf.to_subtype
    refine Finite.of_injective (fun i => Set.rangeFactorization f i.out⁻¹) ?_
    intro i j e
    rw [← i.out_eq, ← j.out_eq]
    exact QuotientGroup.eq.mpr (funext fun z =>
      (congrFun (congrArg Subtype.val e) (j.out.1 z)).trans (congrArg (theta ch) (j.out.1.left_inv z)))
  have : (H.subgroupOf Γ).FiniteIndex :=
    ⟨Subgroup.relIndex_ne_zero_trans (show H.relIndex G ≠ 0 from Nat.card_pos.ne') hΓ.commensurable.2.relIndex_ne_zero⟩
  let K := (H.subgroupOf Γ).normalCore
  refine ⟨_,Subgroup.map_subtype_le K, ?_, ?_, ?_⟩
  · rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective Γ.subtype_injective]
    exact Subgroup.FiniteIndex.index_ne_zero
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective Γ.subtype_injective]
    infer_instance
  · rintro _ ⟨e,he,rfl⟩
    exact (H.subgroupOf Γ).normalCore_le he

omit [Nonempty ι] in
lemma theta_open (b : Set (Set ι)) :
    ∃ U : (PVar ι).X.Opens, ∀ x : pts (PVar ι),
      x.1.support ∈ U ↔ cp x ∈ thetaGood b := by
  let S := ⋂ s : b, ⋃ i : s.1, (chart i.1 : Set (PSpace ι))
  have ho : IsOpen S := isOpen_iInter_of_finite fun _ => isOpen_iUnion fun _ => (chart _).2
  refine ⟨relSnd _ _ ⁻¹ᵁ ⟨_,ho⟩, fun x => ?_⟩
  change relSnd _ _ x.1.support ∈ S ↔ _
  rw [← Scheme.pt.support_pt]
  change (cp x).support ∈ S ↔ _
  simp [S, thetaGood, inChart_iff]

theorem fine_model [SliceThetaUniform] [CMDensity] [CMArithmetic]
    [FiniteTheta] [NormalizeImage] [FiniteRET] [CompactTransfer]
    (he : (loc D).Nonempty) (hΓ : GoodLevel D Γ) :
    ∃ Δ : Level D, Δ ≤ Γ ∧ Δ.relIndex Γ ≠ 0 ∧ (Δ.subgroupOf Γ).Normal ∧
      ∃ (S : Var) (v : Dom D → pts S), Model D Δ S v := by
  obtain ⟨ι,_,_,ch,b,_,h⟩ := FiniteTheta.system (g := g) ∅ Set.finite_empty
  obtain ⟨Δ,hs,hi,hn,inv⟩ := shrink h hΓ
  have hΔ := hΓ.mono hs hi
  have := dom_manifold D
  have := dom_connected he
  have := smoothP (ι := ι)
  have := qpP (ι := ι)
  obtain ⟨U,hU⟩ := theta_open b
  refine ⟨Δ,hs,hi,hn, model_open hΔ (theta ch) U (fun z => by
    rw [hU, cp_theta]; exact h.good z.2.1)
    (theta_imm h) ?_ inv (fun z hz => theta_arith h (cm_arith z hz)) (theta_height h)⟩
  intro K hc hk
  obtain ⟨A,ha,hc,h⟩ := h.proper _ (Set.image_subset_iff.mpr (fun x hx => (hU x).mp (hk x hx)))
    (hc.image cp.continuous)
  obtain ⟨L,hL,H⟩ := CompactTransfer.transfer hΔ hc ha
  exact ⟨L,hL, fun z hz =>
    let ⟨_,m⟩ := h z.1 z.2.1 ⟨_,hz,cp_theta ..⟩
    H z _ m⟩

omit [Finite ι] in
lemma theta_puncture (h : ThetaSystem ch blocks) (hΓ : GoodLevel D Γ) (hu : Model D Γ X u)
    {f : pts X → CP ι} (hf : ∀ z : Dom D, f (u z) = thetaMap ch z.1) :
    Puncture f := by
  intro r hr
  let H := {z : ℂ | z.re < 0}
  let z₀ : H := ⟨-1, by simp [H]⟩
  have ho : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have := ho.locallyPathConnectedSpace
  have : ContractibleSpace H := (convex_halfSpace_re_lt _).contractibleSpace ⟨_,z₀.2⟩
  let e : H → pts X := r ∘ Complex.exp ∘ Subtype.val
  have hol (z) : HolAt e z := ((hr (Complex.exp z.1) (by rw [Complex.norm_exp]; positivity) (by
    simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr z.2)).comp
      (holAt_of_analyticAt (analyticAt_id.cexp))).comp (f := Subtype.val) regAt_subtype_val
  obtain ⟨x,hx⟩ := hu.surj (e z₀)
  obtain ⟨t,⟨_,ht⟩,_⟩ := (covering hΓ hu).existsUnique_continuousMap_lifts
    ⟨e,continuous_iff_continuousAt.mpr fun z => (hol z).continuousAt⟩ z₀ x hx
  let τ : ℂ → Mat g := Function.extend Subtype.val (Subtype.val ∘ t) (fun _ => 0)
  have htau : τ ∘ Subtype.val = Subtype.val ∘ t := funext fun z =>
    Subtype.val_injective.extend_apply (Subtype.val ∘ t) (fun _ => 0) z
  apply h.extension _ τ
  intro z hz
  let w : H := ⟨z,hz⟩
  rw [show τ z = (t w).1 from congrFun htau w]
  refine ⟨(t w).2.1, ?_, (hf _).symm.trans (congrArg f (congrFun ht w))⟩
  have i := HolIsoAt.subtype_val (p := w) (ho.mem_nhds w.2)
  have a : HolAt t w :=
    ((hu.iso _).holImmersionAt.regAt_comp_iff t.continuous.continuousAt).mp (by rw [ht]; exact hol w)
  have b : HolAt τ w.1 := i.regAt_comp_iff.mp (by rw [htau]; exact regAt_subtype_val.comp a)
  exact b.analyticAt

lemma desc_fun {Y : Type} (hu : Model D Γ X u)
    (q : Dom D → Y) (inv : ∀ e ∈ Γ, q ∘ e = q) :
    ∃ f : pts X → Y, f ∘ u = q := by
  choose g hg using hu.surj
  refine ⟨q ∘ g, funext fun z => ?_⟩
  obtain ⟨e,h,w⟩ := (hu.orbit ..).mp (hg (u z)).symm
  exact (congrArg q w).symm.trans (congrFun (inv _ h) z)

lemma cm_dense [CMDensity] : Dense {z : Dom D | IsCMPoint z.1} :=
  fun z => closure_subtype.mpr (closure_mono (by intro y hy; exact ⟨⟨y, hy.1⟩,hy.2,rfl⟩)
    (CMDensity.density D z.2))

variable [Borel] [CMDensity] [CMArithmetic]

lemma vf_invariant [ConnectedSpace (Dom D)]
    (h : ThetaSystem ch blocks) (hΓ : GoodLevel D Γ) (hu : Model D Γ X u)
    (inv : ∀ e ∈ Γ, theta ch ∘ e = theta ch) :
    ∀ z : Dom D, vf (theta ch z) = vf (u z) := by
  have := hu.smooth
  have := connected hu
  obtain ⟨f,hf⟩ := desc_fun hu _ inv
  have imm x : HolImmersionAt f x := by
    obtain ⟨z,rfl⟩ := hu.surj x
    exact (hu.iso z).holImmersionAt_comp_iff.mp (by rw [hf]; exact theta_imm h z)
  have eh (z) : f (u z) = theta ch z := congrFun hf z
  obtain ⟨g,hg⟩ := Borel.algebraic (f := cp ∘ f)
    (fun x => (cp_iso _).holAt.comp (imm x).holAt)
    (theta_puncture h hΓ hu fun z => (congrArg cp (eh z)).trans (cp_theta ..))
    (by
      refine (hu.surj.denseRange.dense_image (covering hΓ hu).continuous cm_dense).mono ?_
      rintro _ ⟨z,hz,rfl⟩
      refine ⟨hu.special z hz, ?_⟩
      rw [Function.comp_apply, eh]
      have w := (arith_iff_vf _).mp (theta_arith h (cm_arith z hz))
      obtain ⟨v,hv,m⟩ := cp_vf_rep (theta ch z)
      exact ⟨v,hv, fun i => (bot_mem _).mp (w (m i))⟩)
  have p : (relLift X g).pt = f := funext fun x =>
    cp.injective ((cp_relLift ..).trans (hg x))
  intro z
  rw [← eh, ← p]
  exact vf_of_holImmersionAt (relLift X g) _ (by rw [p]; exact imm _)

variable [NormalizeImage] [FiniteRET] [SliceThetaUniform]

theorem intrinsic (hΓ : GoodLevel D Γ) (hu : Model D Γ X u)
    (h : ThetaSystem ch blocks) (z : Dom D) :
    vf (u z) = vf (theta ch z) := by
  have := dom_manifold D
  have := dom_connected (D := D) ⟨_,z.2⟩
  obtain ⟨Δ,hs,hi,_,inv⟩ := shrink h hΓ
  obtain ⟨Y,v,hv,w⟩ := refine_model hΓ hu hs hi
  exact (w _).trans (vf_invariant h (hΓ.mono hs hi) hv inv z).symm

variable [FiniteTheta]

lemma vf_same {v : Dom D → pts Y} (hΓ : GoodLevel D Γ)
    (hu : Model D Γ X u) (hv : Model D Γ Y v) (z : Dom D) :
    vf (u z) = vf (v z) :=
  let ⟨_,_,_,_,_,_,h⟩ := FiniteTheta.system (g := g) ∅ Set.finite_empty
  (intrinsic hΓ hu h z).trans (intrinsic hΓ hv h z).symm

lemma theta_mem_model (hΓ : GoodLevel D Γ) (hu : Model D Γ X u) (z : Dom D)
    (a b : TChar g) :
    θ₀ a z.1 / θ₀ b z.1 ∈ vf (u z) := by
  obtain ⟨_,_,_,_,_,hs,h⟩ := FiniteTheta.system {a,b} (by simp)
  obtain ⟨i,rfl⟩ := hs (Set.mem_insert a _)
  obtain ⟨j,rfl⟩ := hs (Set.mem_insert_of_mem _ rfl)
  rw [intrinsic hΓ hu h]
  exact theta_mem h z j i

theorem arithmetic (hΓ : GoodLevel D Γ) (hu : Model D Γ X u) (z : Dom D) :
    Arith (u z) ↔ IsArithmetic z.1 := by
  rw [arith_iff_vf]
  refine ⟨fun w a b => (bot_mem _).mp (w (theta_mem_model hΓ hu z a b)), fun hz => ?_⟩
  obtain ⟨_,_,_,_,_,_,h⟩ := FiniteTheta.system (g := g) ∅ Set.finite_empty
  rw [intrinsic hΓ hu h, ← arith_iff_vf]
  exact theta_arith h hz

theorem unique {v : Dom D → pts Y}
    (he : (loc D).Nonempty) (hΓ : GoodLevel D Γ)
    (hu : Model D Γ X u) (hv : Model D Γ Y v) :
    ∃! e : X ≅ Y, e.hom.pt ∘ u = v := by
  have := hu.smooth
  have := hv.smooth
  have := dom_connected he
  have := connected hu
  obtain ⟨f,hf⟩ := desc_fun hu v (fun _ => invariant hv)
  have iso x : HolIsoAt f x := by
    obtain ⟨z,rfl⟩ := hu.surj x
    exact (hu.iso z).comp_iff.mp (by rw [hf]; exact hv.iso z)
  obtain ⟨p,rfl⟩ := regular f (fun x => (iso x).holAt) (fun x => by
    obtain ⟨z,rfl⟩ := hu.surj x
    rw [show f (u z) = v z from congrFun hf z, vf_same hΓ hu hv])
  have : IsIso p := iso_var p
    ⟨fun x y e => by
      obtain ⟨z,rfl⟩ := hu.surj x
      obtain ⟨w,rfl⟩ := hu.surj y
      rw [hu.orbit, ← hv.orbit, ← hf]
      exact e,
    fun y =>
      let ⟨z,h⟩ := hv.surj y
      ⟨_,(congrFun hf z).trans h⟩⟩ iso
  have := Smooth.isReduced X.π
  exact ⟨asIso p,hf,fun _ e => Iso.ext (SFT.Hom.ext_geom kemb (fun x => by
    obtain ⟨z,rfl⟩ := hu.surj x
    exact congrFun (Eq.trans e hf.symm) z))⟩
