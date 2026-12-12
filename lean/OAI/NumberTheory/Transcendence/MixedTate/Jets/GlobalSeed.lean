module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.GlobalRegular
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CompactSpec
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import Mathlib.Topology.Covering.Quotient
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-!
# Building a model from a seed

Apply normalization, then Riemann existence (finite coverings).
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

/-- Proper modulo Γ. -/
def ProperMod {M : Type} [TopologicalSpace M] (Γ : Level D) (f : Dom D → M) : Prop :=
  ∀ K : Set M, IsCompact K → ∃ L : Set (Dom D), IsCompact L ∧
    ∀ z : Dom D, f z ∈ K → ∃ e ∈ Γ, e z ∈ L

structure Seed (Γ : Level D) (u : Dom D → pts X) : Prop where
  qp : IsQuasiProjective X.π
  smooth : Smooth X.π
  imm (z) : HolImmersionAt u z
  proper : ProperMod Γ u
  inv (e) (he : e ∈ Γ) : u ∘ e = u
  special (z : Dom D) : IsCMPoint z.1 → Arith (u z)
  height (z : Dom D) : Order.height (u z).1.support ≤ cdim z

lemma cont (hΓ : GoodLevel D Γ) {e} (he : e ∈ Γ) : Continuous e :=
  continuous_iff_continuousAt.mpr fun z => (hΓ.hol e he z).continuousAt

lemma pull_qp (p : X ⟶ Y) [IsFinite p.hom] (h : IsQuasiProjective Y.π) :
    IsQuasiProjective X.π :=
  let ⟨_,l⟩ := IsQuasiProjective.exists_isAmple Y.π
  (l.pull_affine p.hom).isQuasiProjective _

lemma proper [CManifold (Dom D)] (hu : Model D Γ X u) : ProperMod Γ u := by
  intro K h
  obtain ⟨L,hL,hKL⟩ : ∃ L : Set (Dom D), IsCompact L ∧ K ⊆ u '' L := by
    apply h.induction_on (p := fun s => ∃ L, IsCompact L ∧ s ⊆ u '' L)
    · exact ⟨∅,isCompact_empty, Set.empty_subset _⟩
    · rintro _ _ h ⟨L,hL,e⟩; exact ⟨L,hL,h.trans e⟩
    · rintro _ _ ⟨A,hA,a⟩ ⟨B,hB,b⟩
      exact ⟨_, hA.union hB, by rw [Set.image_union]; exact Set.union_subset_union a b⟩
    · intro x _
      obtain ⟨z,rfl⟩ := hu.surj x
      obtain ⟨s,hs,_,hc,_⟩ := exists_patch z Set.univ univ_mem
      exact ⟨u '' s, mem_nhdsWithin_of_mem_nhds
        ((hu.iso z).map_nhds_eq ▸ image_mem_map hs), s,hc, Set.Subset.rfl⟩
  refine ⟨L,hL, fun z hz => ?_⟩
  obtain ⟨w,hw,e⟩ := hKL hz
  obtain ⟨_,h,rfl⟩ := (hu.orbit z w).mp e.symm
  exact ⟨_, h, hw⟩

lemma invariant (hu : Model D Γ X u) {e} (he : e ∈ Γ) : u ∘ e = u :=
  funext fun z => ((hu.orbit z _).mpr ⟨e,he,rfl⟩).symm

lemma connected [ConnectedSpace (Dom D)] (hu : Model D Γ X u) :
    ConnectedSpace (pts X) :=
  hu.surj.connectedSpace (HolIsoAt.isLocalHomeomorph hu.iso).continuous

lemma seed [CManifold (Dom D)] (hu : Model D Γ X u) : Seed Γ u where
  qp := hu.qp
  smooth := hu.smooth
  imm z := (hu.iso z).holImmersionAt
  proper := proper hu
  inv _ := invariant hu
  special := hu.special
  height z := by
    have := hu.smooth
    rw [(hu.iso z).cdim_eq]
    exact height_le _

section Quotient

variable {Q : Type} [TopologicalSpace Q] {π : Dom D → Q}
  (hΓ : GoodLevel D Γ) (hπ : IsQuotientMap π)
  (eq : ∀ z w, π z = π w ↔ ∃ e ∈ Γ, e z = w)
include hΓ hπ eq

private lemma quot_cover (inj : IsLocallyInjective π) : IsCoveringMap π := by
  refine IsQuotientCoveringMap.isCoveringMap π Γ
    ⟨hπ, ⟨fun e => cont hΓ e.property⟩, ?_, fun z => ?_⟩
  · intro w z
    rw [eq_comm, eq]
    exact ⟨fun ⟨e,h,a⟩ => ⟨⟨e,h⟩,a⟩, fun ⟨⟨e,h⟩,a⟩ => ⟨e,h,a⟩⟩
  obtain ⟨s,ho,hz,i⟩ := inj z
  refine ⟨s,ho.mem_nhds hz, ?_⟩
  rintro ⟨e,h⟩ ⟨_,⟨w,hw,rfl⟩,hw'⟩
  exact Subtype.ext (hΓ.free _ h w (i hw' hw ((eq ..).mpr ⟨_,h,rfl⟩).symm))

variable {p : Q → pts X} (hp : IsLocalHomeomorph (p ∘ π))
include hp

private lemma quot_cover' : IsCoveringMap π := by
  refine quot_cover hΓ hπ eq fun z => ?_
  obtain ⟨s,o,h,i⟩ := hp.isLocallyInjective z
  exact ⟨s,o,h,fun _ a _ b e => i a b (congrArg p e)⟩

private lemma loc_quot : IsLocalHomeomorph p := by
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ,
    ← hπ.surjective.range_eq, ← Set.image_univ]
  exact hp.isLocalHomeomorphOn.of_comp_right
    (quot_cover' hΓ hπ eq hp).isLocalHomeomorph.isLocalHomeomorphOn

private lemma section_quot (x) {y} (e : p x = y) :
    ∃ s ∈ 𝓝 y, ∃ f : pts X → Dom D, ContinuousOn f s ∧
      (∀ t ∈ s, p (π (f t)) = t) ∧ π (f y) = x ∧
      ∀ t ∈ 𝓝 y, π '' (f '' t) ∈ 𝓝 x := by
  obtain ⟨z,rfl⟩ := hπ.surjective x
  obtain ⟨a,h,ha⟩ := hp z
  rw [← e, ← Function.comp_apply (f := p), ha]
  refine ⟨_,a.open_target.mem_nhds (a.map_source h),a.symm,
    a.symm.continuousOn,fun t ht => ?_, congrArg π (a.left_inv h), fun t ht => ?_⟩
  · exact (congrFun ha _).trans (a.right_inv ht)
  refine (quot_cover' hΓ hπ eq hp).isOpenMap.image_mem_nhds ?_
  rw [← congrArg nhds (a.left_inv h), ← a.symm.map_nhds_eq (a.map_source h)]
  exact image_mem_map ht

variable [Smooth X.π]

private lemma t2 : T2Space Q := by
  rw [t2Space_iff_nhds]
  intro x y hxy
  by_cases h : p x ≠ p y
  · have c := (loc_quot hΓ hπ eq hp).continuous
    obtain ⟨s,a,t,b,d⟩ := t2Space_iff_nhds.mp inferInstance h
    exact ⟨_,c.continuousAt a,_,c.continuousAt b,d.preimage p⟩
  obtain ⟨s,a,f,cf,ef,ex,nf⟩ := section_quot hΓ hπ eq hp x (not_ne_iff.mp h)
  obtain ⟨t,b,r,cr,er,ey,nr⟩ := section_quot hΓ hπ eq hp y rfl
  obtain ⟨v,hv,sub,_,hc⟩ := exists_patch _ _ (inter_mem a b)
  refine ⟨_,nf v hv,_,nr v hv, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩ ⟨_,⟨j,hj,rfl⟩,e⟩
  have iji : i = j := (ef _ (sub hi).1).symm.trans ((congrArg p e.symm).trans (er _ (sub hj).2))
  subst j
  obtain ⟨α,hα,ha⟩ := (eq ..).mp e.symm
  have w := (T2Space.isSeparatedMap _).eqOn_of_comp_eqOn hp.isLocallyInjective hc
    ((cont hΓ hα).comp_continuousOn (cf.mono (fun _ h => (sub h).1)))
    (cr.mono (fun _ h => (sub h).2))
    (fun z hz => (congrArg p ((eq ..).mpr ⟨α,hα,rfl⟩).symm).trans
      ((ef _ (sub hz).1).trans (er _ (sub hz).2).symm)) hi ha
  exact hxy (ex.symm.trans (((eq ..).mpr ⟨α,hα,w (mem_of_mem_nhds hv)⟩).trans ey))

private lemma finite_cover (hp' : ProperMod Γ (p ∘ π)) :
    IsCoveringMap p ∧ ∀ y, Set.Finite (p ⁻¹' {y}) := by
  have := t2 hΓ hπ eq hp
  have l := loc_quot hΓ hπ eq hp
  have := locCompact (pts X)
  have prop : IsProperMap p := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨l.continuous, fun K hc => ?_⟩
    obtain ⟨L,hL,h⟩ := hp' K hc
    refine (hL.image hπ.continuous).of_isClosed_subset (hc.isClosed.preimage l.continuous) ?_
    intro x hx
    obtain ⟨z,rfl⟩ := hπ.surjective x
    obtain ⟨_,h,he⟩ := h z hx
    exact ⟨_,he, ((eq ..).mpr ⟨_,h,rfl⟩).symm⟩
  have fin y := (prop.isCompact_preimage (isCompact_singleton (x := y))).finite
    (.of_openPartialHomeomorph p Set.Subset.rfl (fun x _ => by
      obtain ⟨a,h,e⟩ := l x
      exact ⟨a,h,e.symm⟩))
  exact ⟨isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (prop.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun y _ => fin y) l.isLocalHomeomorphOn), fin⟩

end Quotient

lemma covering (hΓ : GoodLevel D Γ) (hu : Model D Γ X u) :
    IsCoveringMap u :=
  let h := HolIsoAt.isLocalHomeomorph hu.iso
  quot_cover hΓ (h.isOpenMap.isQuotientMap h.continuous hu.surj) hu.orbit h.isLocallyInjective

lemma etale_iso [Smooth X.π] [Smooth Y.π] (p : X ⟶ Y) [Etale p.hom] (x : pts X) :
    HolIsoAt p.pt x :=
  (p.hom.etaleAt_iff_holIsoAt p.over (X.π.smoothAt _) (Y.π.smoothAt _)).mp (p.hom.etaleAt _)

lemma factor_vf {v : Dom D → pts Y} (hu : Seed Γ u) (iv : ∀ z, HolIsoAt v z)
    (p : Y ⟶ X) (hp : p.pt ∘ v = u) (z : Dom D) :
    vf (u z) = vf (v z) := by
  rw [← hp]
  exact vf_of_holImmersionAt _ _ ((iv z).holImmersionAt_comp_iff.mp (by rw [hp]; exact hu.imm z))

lemma factor_special {v : Dom D → pts Y} (hu : Seed Γ u) (iv : ∀ z, HolIsoAt v z)
    (p : Y ⟶ X) (hp : p.pt ∘ v = u) (z : Dom D) (hz : IsCMPoint z.1) : Arith (v z) := by
  rw [arith_iff_vf, ← factor_vf hu iv p hp, ← arith_iff_vf]
  exact hu.special z hz

variable [ConnectedSpace (Dom D)]

private lemma model_iso [FiniteRET] [ConnectedSpace X.X] (hΓ : GoodLevel D Γ)
    (hu : Seed Γ u) (iso : ∀ z, HolIsoAt u z) :
    ∃ (Y : Var) (v : Dom D → pts Y) (p : Y ⟶ X),
      Model D Γ Y v ∧ p.pt ∘ v = u := by
  let Q := Quotient (MulAction.orbitRel Γ (Dom D))
  let π : Dom D → Q := Quotient.mk _
  have hπ : IsQuotientMap π := isQuotientMap_quotient_mk'
  have eq : ∀ z w, π z = π w ↔ ∃ e ∈ Γ, e z = w := by
    intro z w
    rw [eq_comm]
    exact Quotient.eq''.trans
      ⟨fun ⟨⟨_,h⟩,a⟩ => ⟨_,h,a⟩, fun ⟨_,h,a⟩ => ⟨⟨_,h⟩,a⟩⟩
  let r : Q → pts X := Quotient.lift u (by
    rintro w z ⟨⟨_,h⟩,rfl⟩
    exact congrFun (hu.inv _ h) z)
  have := hu.smooth
  obtain ⟨hc,hf⟩ := finite_cover (p := r) hΓ hπ eq (HolIsoAt.isLocalHomeomorph iso) hu.proper
  have := hπ.surjective.connectedSpace hπ.continuous
  obtain ⟨Y,p,e,f,et,he⟩ := FiniteRET.algebraize r hc hf
  have : Smooth Y.π := by rw [← p.over]; infer_instance
  let v := e ∘ π
  have hp : p.pt ∘ v = u := by rw [← show r ∘ π = u from rfl, ← he]; rfl
  have iv z : HolIsoAt v z :=
    ((etale_iso p _).postcomp_iff (e.continuous.comp hπ.continuous).continuousAt).mp
      (show HolIsoAt (p.pt ∘ v) z by rw [hp]; exact iso z)
  exact ⟨Y,v,p, ⟨pull_qp p hu.qp, this, e.surjective.comp hπ.surjective, iv,
    fun _ _ => e.injective.eq_iff.trans (eq ..), factor_special hu iv p hp⟩, hp⟩

variable [CManifold (Dom D)]

lemma normalize [NormalizeImage] (hΓ : GoodLevel D Γ) (hu : Seed Γ u) :
    ∃ (Y : Var) (p : Y ⟶ X) (v : Dom D → pts Y), Seed Γ v ∧
      IsIntegral Y.X ∧ (∀ z : Dom D, topologicalKrullDim Y.X = cdim z) ∧
      IsFinite p.hom ∧ p.pt ∘ v = u ∧ Function.Surjective v ∧
      ∀ z, HolIsoAt v z := by
  have := hu.smooth
  obtain ⟨Y,p,v,int,s,d,f,hp,surj,iso,inv⟩ :=
    factor u hu.imm (fun K hK =>
      let ⟨L,hL,h⟩ := hu.proper K hK
      ⟨L,hL, fun z hz =>
        let ⟨_,he,he'⟩ := h z hz
        ⟨_,cont hΓ he, hu.inv _ he, he'⟩⟩) hu.height
  refine ⟨Y,p,v,?_,int,d,f,hp,surj,iso⟩
  refine ⟨pull_qp p hu.qp, s, fun z => (iso z).holImmersionAt, ?_,
    fun _ he => inv _ (cont hΓ he) (hu.inv _ he), factor_special hu iso p hp,
    fun z => by rw [(iso z).cdim_eq]; exact height_le _⟩
  intro K hK
  obtain ⟨L,hL,h⟩ := hu.proper _ (hK.image (SFT.Hom.continuous_pt p _))
  exact ⟨L,hL, fun z hz => h z ⟨_,hz,congrFun hp z⟩⟩

theorem seed_model [NormalizeImage] [FiniteRET] (hΓ : GoodLevel D Γ) (hu : Seed Γ u) :
    ∃ (Y : Var) (v : Dom D → pts Y),
      Model D Γ Y v ∧ ∀ z, vf (u z) = vf (v z) := by
  obtain ⟨Z,p,w,hw,int,_,_,hp,_,iso⟩ := normalize hΓ hu
  obtain ⟨Y,v,q,hv,hq⟩ := model_iso hΓ hw iso
  exact ⟨Y,v,hv, fun z =>
    (factor_vf hu iso p hp z).trans (factor_vf hw hv.iso q hq z)⟩

variable {Δ : Level D}

omit [ConnectedSpace (Dom D)] [CManifold (Dom D)] in
lemma ProperMod.refine {M : Type} [TopologicalSpace M] {f : Dom D → M}
    (hp : ProperMod Γ f) (hΓ : GoodLevel D Γ) (hi : Δ.relIndex Γ ≠ 0) :
    ProperMod Δ f := by
  have : (Δ.subgroupOf Γ).FiniteIndex := ⟨hi⟩
  intro K hK
  obtain ⟨L,hL,h⟩ := hp K hK
  refine ⟨⋃ i : Γ ⧸ Δ.subgroupOf Γ, (i.out.val⁻¹ : Equiv.Perm (Dom D)) '' L,
    isCompact_iUnion (fun i => hL.image (cont hΓ (Γ.inv_mem i.out.property))), ?_⟩
  intro z hz
  obtain ⟨e,he,a⟩ := h z hz
  let i : Γ ⧸ Δ.subgroupOf Γ := (⟨e,he⟩ : Γ)
  exact ⟨i.out.val⁻¹ * e, (QuotientGroup.eq (s := Δ.subgroupOf Γ) (b := ⟨e,he⟩)).mp i.out_eq,
    Set.mem_iUnion.mpr ⟨i,_,a,rfl⟩⟩

lemma refine_model [NormalizeImage] [FiniteRET] (hΓ : GoodLevel D Γ) (hu : Model D Γ X u)
    (hs : Δ ≤ Γ) (hi : Δ.relIndex Γ ≠ 0) :
    ∃ (Y : Var) (v : Dom D → pts Y),
      Model D Δ Y v ∧ ∀ z, vf (u z) = vf (v z) :=
  seed_model (hΓ.mono hs hi) { seed hu with
    proper := (proper hu).refine hΓ hi
    inv := fun _ he => invariant hu (hs he) }

lemma qpP {ι : Type} [Finite ι] : IsQuasiProjective (PVar ι).π := by
  change IsQuasiProjective (Limits.prod.fst (Y := PSpace ι))
  infer_instance

lemma model_open [NormalizeImage] [FiniteRET] (hΓ : GoodLevel D Γ)
    (u : Dom D → pts X) [Smooth X.π] [IsQuasiProjective X.π]
    (U : X.X.Opens) (hU : ∀ z, (u z).1.support ∈ U)
    (imm : ∀ z, HolImmersionAt u z)
    (hp : ∀ K : Set (pts X), IsCompact K → (∀ x ∈ K, x.1.support ∈ U) →
      ∃ L, IsCompact L ∧ ∀ z : Dom D, u z ∈ K → ∃ e ∈ Γ, e z ∈ L)
    (inv : ∀ e ∈ Γ, u ∘ e = u)
    (special : ∀ z : Dom D, IsCMPoint z.1 → Arith (u z))
    (height : ∀ z, Order.height (u z).1.support ≤ cdim z) :
    ∃ (S : Var) (v : Dom D → pts S), Model D Γ S v := by
  let Y := X.openSub U
  let p : Y ⟶ X := X.openImm U
  have : Smooth Y.π := by rw [← p.over]; infer_instance
  have qp : IsQuasiProjective Y.π := by
    rw [← p.over]
    have := IsQuasiProjective.of_isImmersion p.hom
    infer_instance
  have w (x : pts X) : x ∈ Set.range p.pt ↔ x.1.support ∈ U := by
    rw [SFT.Hom.mem_range_analytic_pt, show Set.range p.hom = _ from U.range_ι]
    rfl
  choose v hv using fun z => (w _).mpr (hU z)
  have emb := SFT.Hom.isOpenEmbedding_pt p kemb
  have ip x := (etale_iso p x).holImmersionAt
  have field z : vf (u z) = vf (v z) := by rw [← hv]; exact vf_of_holImmersionAt p _ (ip _)
  suffices Seed Γ v from let ⟨_,_,h,_⟩ := seed_model hΓ this; ⟨_,_,h⟩
  refine ⟨qp,this, fun z => ?_, fun K hc => ?_, fun e he => funext fun z => ?_,
    fun z hz => ?_, fun z => (height_le_of_vf_le (field z).ge).trans (height z)⟩
  · have i : HolImmersionAt (p.pt ∘ v) z := by rw [show p.pt ∘ v = u from funext hv]; exact imm z
    have c := emb.isInducing.continuousAt_iff.mpr i.holAt.continuousAt
    exact .of_comp (ip _).holAt (((ip _).regAt_comp_iff c).mp i.holAt) i
  · obtain ⟨L,hL,h⟩ := hp _ (hc.image emb.continuous) (fun x hx =>
      (w _).mp (Set.image_subset_range _ _ hx))
    exact ⟨L,hL, fun z hz => h z ⟨_, hz, hv z⟩⟩
  · apply emb.injective
    rw [Function.comp_apply, hv, hv]
    exact congrFun (inv e he) z
  · rw [arith_iff_vf, ← field, ← arith_iff_vf]
    exact special z hz
