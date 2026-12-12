module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.GlobalIdentification
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CompactSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.ThetaSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.BorelSpec
public import OAI.NumberTheory.Transcendence.Geo.RET.Spec
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.DomainAPI
import OAI.NumberTheory.Transcendence.MixedTate.Jets.GlobalConsequences
import OAI.NumberTheory.Transcendence.MixedTate.Jets.GlobalSymmetric
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen

/-!
# Slice models: descent

Given a model at fine (normal) level, the finite group acts
on it. Mapping into projective space via the symmetric product
on each free orbit gives a seed at our original level.

Final assembly step for the nonempty slice models theorem.
-/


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


lemma proper_open (p : X ⟶ Y) [Smooth X.π]
    (hp : IsProperMap (Set.rangeFactorization (p.pt : pts X → _))) :
    ∃ U : Y.X.Opens, (∀ x : pts X, (p.pt x).1.support ∈ U) ∧
      ∀ K : Set (pts Y), IsCompact K → (∀ y ∈ K, y.1.support ∈ U) →
        IsCompact (p.pt ⁻¹' K) := by
  let A := Set.range p.hom
  let R := Set.range (p.pt : pts X → _)
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have : LocallyOfFinitePresentation p.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : AlgebraicGeometry.IsNoetherian Y.X := {}
  have c : IsConstructible A := by simpa [A] using p.hom.isConstructible_image .univ
  have d : IsLocallyConstructible (closure A \ A) :=
    (IsConstructible.sdiff ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
      isClosed_closure.isOpen_compl).of_compl c).isLocallyConstructible
  have bad : closure (closure R \ R) = {y | y.1.support ∈ closure (closure A \ A)} := by
    have e : closure R \ R = {y | y.1.support ∈ closure A \ A} := by
      rw [show closure R = _ from p.hom.closure_range_an kemb p.over]
      ext y
      exact and_congr_right (fun _ => not_congr (SFT.Hom.ac_mem_range p _))
    rw [e]
    exact Y.π.closure_anSupport_locallyConstructible kemb d
  have := locCompact (pts X)
  refine ⟨⟨(closure (closure A \ A))ᶜ, isClosed_closure.isOpen_compl⟩,
    fun x => show p.pt x ∉ {y : pts Y | y.1.support ∈ closure (closure A \ A)} by
      rw [← bad]; exact avoids hp x, fun K hc hk => ?_⟩
  have e : Subtype.val '' ((Subtype.val : R → _) ⁻¹' K) = K ∩ closure R := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    ext y
    exact and_congr_right (fun h => ⟨fun w => subset_closure w, fun w => by
      by_contra n
      exact hk y h (Set.ext_iff.mp bad y |>.mp (subset_closure ⟨w,n⟩))⟩)
  exact hp.isCompact_preimage (K := Subtype.val ⁻¹' K)
    (IsEmbedding.subtypeVal.isCompact_iff.mpr (by rw [e]; exact hc.inter_right isClosed_closure))

variable {Δ : Level D}

section Descend

variable [NormalizeImage] [FiniteRET] [ConnectedSpace (Dom D)] [CManifold (Dom D)]

lemma descend_fun (hΓ : GoodLevel D Γ) (hu : Model D Δ X u) (hs : Δ ≤ Γ)
    [Smooth Y.π] [IsQuasiProjective Y.π]
    (f : pts X → pts Y)
    (hp : IsProperMap (Set.rangeFactorization f))
    (imm : ∀ x, HolImmersionAt f x)
    (field : ∀ x, vf (f x) ≤ vf x)
    (inv : ∀ e ∈ Γ, (f ∘ u) ∘ e = f ∘ u) :
    ∃ (S : Var) (v : Dom D → pts S), Model D Γ S v := by
  have := hu.smooth
  have := connected hu
  obtain ⟨p,rfl⟩ := regular f (fun x => (imm x).holAt) field
  obtain ⟨U,mem,h⟩ := proper_open p hp
  refine model_open hΓ (p.pt ∘ u) U (fun _ => mem _)
    (fun z => (imm _).comp (hu.iso z).holImmersionAt) ?_ inv ?_
    (fun z => (height_le_of_vf_le (field _)).trans ((seed hu).height z))
  · intro K hc hk
    obtain ⟨L,hL,w⟩ := proper hu _ (h K hc hk)
    exact ⟨L,hL,fun z hz => let ⟨_,he,a⟩ := w z hz; ⟨_,hs he,a⟩⟩
  · intro z hz
    exact (arith_iff_vf _).mpr ((field _).trans ((arith_iff_vf _).mp (hu.special _ hz)))

lemma descend_orbit (hΓ : GoodLevel D Γ) (hu : Model D Δ X u) (hs : Δ ≤ Γ)
    {J : Type} [Finite J] (q : J → (X ⟶ X))
    (j : J) (qid : ∀ t : pts X, (q j).pt t = t)
    (inj : ∀ t : pts X, Function.Injective (fun i => (q i).pt t))
    (perm : ∀ e ∈ Γ, ∃ τ : Equiv.Perm J,
      ∀ z i, (q i).pt (u (e z)) = (q (τ i)).pt (u z)) :
    ∃ (S : Var) (v : Dom D → pts S), Model D Γ S v := by
  classical
  have := hu.smooth
  obtain ⟨ι,_,b,hb⟩ := hu.qp.embedding
  let r := PSpace.relLift X b
  have : IsImmersion r.hom := hb
  let e := cp ∘ r.pt
  have emb : HolEmbedding e :=
    (HolEmbedding.ofHomeomorph cp (fun x => (cp_iso x).holAt)
      (fun x => (cp_symm_iso x).holAt)).comp (r.hom.holEmbedding_an r.over)
  let x := fun t i => e ((q i).pt t)
  have hx : (fun t => x t j) = e := funext fun t => congrArg e (qid t)
  have hol (t) (i) : HolAt (fun a => x a i) t := (emb.holAt _).comp (holPt (q i) t)
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite J
  have := smoothP (ι := J → ι)
  have := qpP (ι := J → ι)
  refine descend_fun hΓ hu hs (cp.symm ∘ Symmetric.symm ∘ x)
    (Symmetric.proper x ?_ j ?_ ?_) ?_ ?_ ?_
  · exact continuous_pi (fun i => continuous_iff_continuousAt.mpr fun t => (hol t i).continuousAt)
  · rw [hx]
    exact emb.isEmbedding.isInducing
  · exact fun a i => ⟨_,congrFun hx _⟩
  · intro t
    exact (cp_symm_iso _).holImmersionAt.comp
      (Symmetric.immersion (x := x) (hol t) (emb.injective.comp (inj t)) (j := j)
        (by rw [hx]; exact emb.holImmersion t))
  · intro t
    apply Symmetric.vf_le
    intro i
    change vf (cp.symm (cp _)) ≤ _
    rw [Homeomorph.symm_apply_apply]
    exact (vf_image_le ..).trans (vf_image_le ..)
  · intro α hα
    obtain ⟨τ,h⟩ := perm _ hα
    funext z
    simp only [Function.comp_apply,
      show x (u (α z)) = x (u z) ∘ τ from funext fun i => congrArg e (h z i), Symmetric.perm]

end Descend

lemma transported (hΓ : GoodLevel D Γ) (hu : Model D Δ X u) (hs : Δ ≤ Γ)
    (n : (Δ.subgroupOf Γ).Normal) (e : Γ) :
    Model D Δ X (u ∘ e.1) where
  qp := hu.qp
  smooth := hu.smooth
  surj := hu.surj.comp e.1.surjective
  iso z := (hu.iso _).comp
    ⟨hΓ.hol _ e.2 z, e.1.symm, hΓ.hol _ (Γ.inv_mem e.2) _,
      Eventually.of_forall e.1.left_inv, Eventually.of_forall e.1.right_inv⟩
  special z hz := hu.special _ (hΓ.cm _ e.2 z hz)
  orbit z w := by
    rw [Function.comp_apply, Function.comp_apply, hu.orbit]
    constructor
    · rintro ⟨a,h,g⟩
      refine ⟨e.1⁻¹ * a * e.1, n.conj_mem' ⟨a,hs h⟩ h e, ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, g]
      exact e.1.left_inv w
    · rintro ⟨a,h,rfl⟩
      refine ⟨e.1 * a * e.1⁻¹, n.conj_mem ⟨a,hs h⟩ h e, ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.mpr rfl]

variable [NormalizeImage] [FiniteRET] [SliceThetaUniform]
  [Borel] [CMDensity] [CMArithmetic] [FiniteTheta] [CompactTransfer]

theorem existence (he : (loc D).Nonempty) (hΓ : GoodLevel D Γ) :
    ∃ (S : Var) (v : Dom D → pts S), Model D Γ S v := by
  obtain ⟨Δ,hs,hi,n,X,u,hu⟩ := fine_model he hΓ
  have hΔ := hΓ.mono hs hi
  have := dom_manifold D
  have := dom_connected he
  let J := Γ ⧸ Δ.subgroupOf Γ
  let ρ : Γ →* J := QuotientGroup.mk' _
  have : (Δ.subgroupOf Γ).FiniteIndex := ⟨hi⟩
  have eq (z) (e f : Γ) : u (e.1 z) = u (f.1 z) ↔ ρ e = ρ f := by
    let t := e⁻¹ * f
    calc
      _ ↔ (u ∘ e.1) z = (u ∘ e.1) (t.1 z) := by
        change _ ↔ _ = u (e.1 (e.1.symm (f.1 z)))
        simp
      _ ↔ _ := by
        rw [(transported hΓ hu hs n e).orbit,
          show ρ e = ρ f ↔ t.1 ∈ Δ from QuotientGroup.eq]
        refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
        rintro ⟨a,h,w⟩
        have ta : t.1 = a := inv_mul_eq_one.mp
          (hΓ.free _ (Γ.mul_mem (Γ.inv_mem t.2) (hs h)) z (by
            rw [Equiv.Perm.mul_apply, w]; exact t.1.left_inv z))
        rwa [ta]
  choose q hq using show ∀ i : J, ∃ q : X ⟶ X, ∀ z, q.pt (u z) = u (i.out.1 z) from fun i =>
    let ⟨e,w,_⟩ := unique he hΔ hu (transported hΓ hu hs n i.out)
    ⟨e.hom,congrFun w⟩
  have out (i : J) : ρ i.out = i := i.out_eq
  refine descend_orbit hΓ hu hs q 1 ?_ ?_ ?_
  · intro x
    obtain ⟨z,rfl⟩ := hu.surj x
    rw [hq]
    exact (eq z _ 1).mpr (by rw [out,map_one])
  · intro x
    obtain ⟨z,rfl⟩ := hu.surj x
    intro i j h
    beta_reduce at h
    rw [hq,hq,eq,out,out] at h
    exact h
  · intro a ha
    let e : Γ := ⟨a,ha⟩
    refine ⟨Equiv.mulRight (ρ e), fun z i => ?_⟩
    rw [hq,hq]
    exact (eq z (i.out * e) _).mpr (by rw [map_mul,out,out]; rfl)

end Global

public theorem Models.assemblyStep [NormalizeImage] [FiniteRET] [SliceThetaUniform]
  [Borel] [CMDensity] [CMArithmetic] [FiniteTheta] [CompactTransfer] :
    Models where
  exists_model _ _ := Global.existence
  unique _ _ he hΓ _ _ _ _ := Global.unique he hΓ
  subdomain _ _ hΓ _ _ := Global.subdomain hΓ
  manifold := Global.dom_manifold
  arithmetic _ _ hΓ _ _ := Global.arithmetic hΓ
  theta_fit _ _ hΓ _ _ hu z _ _ _ h := Global.theta_fit hΓ hu z h
  exists_coord _ _ := Global.coord
  arith_iff _ := arith_iff_point


/-! ## Corroborations -/

public theorem ModelIdentification.assemblyStep [SliceThetaUniform] : ModelIdentification where
  coordinate S x _ _ y := by
    -- work over any open subscheme U; raw functions representing
    -- coordinates there always extend as raw functions
    constructor
    · rintro ⟨hx,w,hw,c,e⟩
      obtain ⟨U,hU,a,et,over,r⟩ := c.exists_affineSpace_raw w hw
      refine ⟨hx,U,hU,a,et,over,?_⟩
      filter_upwards [e, (Scheme.pt.continuous_support.comp continuous_subtype_val).continuousAt
        (U.2.mem_nhds hU)] with t h hU'
      obtain ⟨z,hz⟩ := (U.ι.ac_mem_range t.1).mpr (by rw [U.range_ι]; exact hU')
      exact ⟨z,hz,h.trans (funext fun i => by
        rw [← hz, ← AffineSpace.eval_raw, Scheme.pt.eval_pt, Scheme.pt.eval_pt, r])⟩
    · rintro ⟨hx,U,hU,a,et,over,e⟩
      choose w hw using fun i => U.ι.rawMap_surjective (a.rawMap (AffineSpace.raw _ i))
      let s : U.toScheme := ⟨_,hU⟩
      refine ⟨hx,w,fun i => ?_,
        (Scheme.Hom.chart_iff_affineSpace U.ι a over (fun i => (hw i).symm) s).mpr (a.etaleAt _), ?_⟩
      · apply (U.ι.regAt_rawMap_iff s (w i)).mp
        rw [hw]
        exact (AffineSpace.regAt_raw ..).map _
      · filter_upwards [e] with t h
        obtain ⟨z,hz,r⟩ := h
        funext i
        rw [r, ← AffineSpace.eval_raw, ← hz, Scheme.pt.eval_pt, Scheme.pt.eval_pt, hw]
  quotient D Γ he hΓ S u hu := by
    have := hu.smooth
    have := Global.dom_connected he
    have := (SFT.connected_complex_pt_iff S kemb).mp (Global.connected hu)
    have cov := Global.covering hΓ hu
    refine ⟨S.π.isIntegral_of_smooth,cov,?_⟩
    let f : C(Dom D,pts S) := ⟨u,cov.continuous⟩
    have h : IsQuotientMap (f : Dom D → pts S) := cov.isQuotientMap hu.surj
    have e : MulAction.orbitRel Γ (Dom D) = Setoid.ker f := by
      ext x y
      change (_ ↔ u x = u y)
      rw [eq_comm, hu.orbit]
      exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨_,a,b⟩, fun ⟨_,a,b⟩ => ⟨⟨_,a⟩,b⟩⟩
    rw [e]
    exact ⟨h.homeomorph,rfl⟩
