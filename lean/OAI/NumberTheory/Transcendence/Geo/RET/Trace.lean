module

public import OAI.NumberTheory.Transcendence.Geo.RET.Normalize
public import OAI.NumberTheory.Transcendence.Curves.Paths.Covering
public import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.Proper

/-!
# Trace construction for finite Riemann existence

It suffices to dominate a topological cover, after shrinking, by
an algebraic cover (even after finite étale projection of the base).
We take the trace of an algebraic function on that dominating cover
to get an analytic separator for the normalization criterion.
-/

noncomputable section

open AlgebraicGeometry Filter Set Topology
open CategoryTheory hiding IsConnected IsDiscrete
open OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Analytic

section

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [Plots X] {p : E → X}

public lemma holIsoAt_induced (hp : IsLocalHomeomorph p) (e : E) :
    letI := Plots.induced p; HolIsoAt p e := by
  obtain ⟨f, he, rfl⟩ := hp e
  have hr : f ∘ f.symm =ᶠ[𝓝 (f e)] id :=
    (f.open_target.eventually_mem (f.map_source he)).mono fun _ => f.right_inv
  let := Plots.induced f
  refine ⟨regAt_induced _ hp.continuous, f.symm, ?_,
    (f.open_source.eventually_mem he).mono fun _ => f.left_inv, hr⟩
  refine regAt_induced_of_comp f ?_ (regAt_id.congr hr.symm)
  exact (f.open_target.eventually_mem (f.map_source he)).mono fun _ => f.symm.continuousAt

public lemma holAt_trace [Plots E] (hp : IsCoveringMap p)
    (hi : ∀ e, HolImmersionAt p e)
    {f : E → ℂ} (hf : ∀ e, HolAt f e) (x : X) (hfin : (p ⁻¹' {x}).Finite) :
    HolAt (fun y => ∑ᶠ e : Pfiber p y, f e) x := by
  obtain ⟨_, s, hx, hs, _, b, hb⟩ := hp x
  let σ (i : Pfiber p x) (y : s) : E := (b.symm (y, i)).val
  have hσ i (y : s) : p (σ i y) = y := by simp [σ, ← hb]
  let : Fintype (Pfiber p x) := hfin.fintype
  have : HolIsoAt Subtype.val (⟨x, hx⟩ : s) := .subtype_val (hs.mem_nhds hx)
  apply this.regAt_comp_iff.mp
  have eq (y : s) : (∑ᶠ e : Pfiber p y.val, f e) = ∑ i : Pfiber p x, f (σ i y) := by
    let a i : Pfiber p y.val := ⟨σ i y, hσ i y⟩
    have ha : Function.Bijective a := by
      constructor
      · intro i j h
        have h' : b.symm (y, i) = b.symm (y, j) := Subtype.ext (by
          have := congrArg Subtype.val h
          exact this)
        exact congrArg Prod.snd (b.symm.injective h')
      · rintro ⟨e, he : p _ = _⟩
        let z : p ⁻¹' s := ⟨e, show p e ∈ s from he ▸ y.property⟩
        refine ⟨(b z).2, ?_⟩
        suffices b.symm (y, (b z).2) = z from Subtype.ext (by
          have := congrArg Subtype.val this
          exact this)
        have : (y, (b z).2) = b z := Prod.ext (Subtype.ext ((hb z).trans he).symm) rfl
        rw [this, b.symm_apply_apply]
    rw [← finsum_comp_equiv (Equiv.ofBijective a ha), finsum_eq_sum_of_fintype]
    rfl
  simp only [Function.comp_def, eq]
  refine RegAt.sum fun i _ => (hf _).fun_comp ?_
  have h : Continuous (σ i) := by unfold σ; fun_prop
  apply ((hi _).regAt_comp_iff h.continuousAt).mp
  rw [show p ∘ σ i = Subtype.val from funext (hσ i)]
  exact this.holAt

end

variable {k : Type} [Field k] {X Y : SFT (Sp k)} {s : (Sp k).pt ℂ}

open Scheme

private abbrev ev (y : Y.pt s) : Γ(Y.X, ⊤) →+* ℂ :=
  (Y.X.toSpecΓ.pt y.val).toRingHom

private lemma mem_basic (y : Y.pt s) (r : Γ(Y.X, ⊤)) :
    y.val.support ∈ Y.X.basicOpen r ↔ ev y r ≠ 0 := by
  rw [← Scheme.toSpecΓ_preimage_basicOpen]
  change Y.X.toSpecΓ y.val.support ∈ PrimeSpectrum.basicOpen r ↔ _
  erw [← pt.support_pt, PrimeSpectrum.mem_basicOpen, Sp.support_asIdeal_field]
  rfl

private lemma isolate [IsAlgClosed k] (p : Y ⟶ X)
    [IsAffine Y.X] [LocallyQuasiFinite p.hom] [Nonempty Y.X]
    (s : (Sp k).pt ℂ) :
    ∃ (y : Y.pt s) (r : Γ(Y.X, ⊤)), ev y r ≠ 0 ∧
      ∀ z : Y.pt s, p.pt z = p.pt y → z ≠ y → ev z r = 0 := by
  obtain ⟨y₀, _⟩ := SFT.exists_ratPt_mem (X := Y) univ_nonempty isOpen_univ.isLocallyClosed
  let y := Y.ratMap s y₀
  have hy : y.val.support = y₀.val.support := by
    dsimp only [y]
    rw [SFT.val_ratMap, pt.support_map]
  obtain ⟨U, ho, hU⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
    (p.hom.isDiscrete_preimage_singleton (p.hom y.val.support)) y.val.support rfl
  have h : y.val.support ∈ U := inter_subset_left (hU.symm ▸ mem_singleton _)
  obtain ⟨r, hr, hry⟩ := (isAffineOpen_top Y.X).exists_basicOpen_le (V := ⟨U, ho⟩) ⟨_, h⟩ trivial
  refine ⟨y, r, (mem_basic y r).mp hry, fun z he hne => ?_⟩
  by_contra hn
  obtain hz : z.val.support = y.val.support := by
    rw [← mem_singleton_iff, ← hU]
    refine ⟨hr ((mem_basic z r).mpr hn), ?_⟩
    change p.hom _ = _
    rw [← pt.support_pt, ← pt.support_pt]
    exact congrArg pt.support (congrArg Subtype.val he)
  apply hne
  refine Subtype.ext (pt.ext_of_surjective_mapRes Y.π ?_ (hz.trans hy) hy (z.2.trans y.2.symm))
  rw [← pt.surjective_res_iff, ← pt.exists_rational_iff]
  exact ⟨y₀.val, rfl, y₀.property⟩

private lemma alg_ev [IsAffine X.X] (p : Y ⟶ X) [IsFinite p.hom]
    (y : Y.pt s) (K : Subfield ℂ) (hK : (p.pt y).val.evalField ≤ K) (r : Γ(Y.X, ⊤)) :
    IsAlgebraic K (ev y r) := by
  let f := p.hom.appTop.hom
  have hf : f.IsIntegral :=
    (IsFinite.finite_app _ _ (isAffineOpen_top X.X)).to_isIntegral
  have e : ev (p.pt y) = (ev y).comp f := by
    change (X.X.toSpecΓ.pt (p.hom.pt y.val)).toRingHom = _
    rw [← pt.pt_comp, Scheme.toSpecΓ_naturality, pt.pt_comp]
    erw [Sp.map_pt f, Sp.toRingHom_pt]
  have hm (x) : ev (p.pt y) x ∈ K := by
    apply hK
    apply pt.evalField_pt_le X.X.toSpecΓ
    exact (pt.mem_evalField_sp _ _).mpr ⟨x, 1, by simp, by simp [ev]⟩
  let g := (ev (p.pt y)).codRestrict K hm
  have : ((algebraMap K ℂ).comp g).IsIntegralElem (ev y r) := by
    change (ev (p.pt y)).IsIntegralElem _
    rw [e]
    exact (hf r).map _
  exact IsIntegral.isAlgebraic this.of_comp

section

variable {B : Scheme.{0}} {V W : SFT B} {b : B.pt ℂ} (p : V ⟶ W) [Etale p.hom]

public lemma _root_.AlgebraicGeometry.SFT.Hom.holIsoAt_pt (x : V.pt b) :
    HolIsoAt p.pt x :=
  p.hom.holIsoAt_an p.over x

public lemma _root_.AlgebraicGeometry.SFT.Hom.finCovering_pt [IsFinite p.hom] :
    FinCovering (p.pt : V.pt b → _) :=
  .of_proper (p.hom.isProperMap_an p.over) (HolIsoAt.isLocalHomeomorph p.holIsoAt_pt)

end

public lemma separator_of_dominated
    [IsAlgClosed k] {M : Type} [TopologicalSpace M] [Plots M]
    {q : M → X.pt s} (hq : FinCovering q) (hq' : ∀ m, HolIsoAt q m)
    (p : Y ⟶ X) [IsFinite p.hom] [Etale p.hom] [IsAffine X.X] [Nonempty Y.X]
    {l : Y.pt s → M} (hl : Continuous l) (hw : q ∘ l = p.pt) :
    ∃ (τ : M → ℂ) (x : M), (∀ m, HolAt τ m) ∧
      (∀ m K, (q m).val.evalField ≤ K → IsAlgebraic ↥K (τ m)) ∧
      ∀ m, q m = q x → τ m = τ x → m = x := by
  have := isAffine_of_isAffineHom p.hom
  obtain ⟨y, r, hr, h0⟩ := isolate p s
  let τ (m) := ∑ᶠ e : Pfiber l m, ev e.val r
  have hc : FinCovering l := hq.of_comp hl (hw.symm ▸ p.finCovering_pt)
  refine ⟨τ, l y, fun m => ?_, fun m K hK => ?_, fun m hm he => ?_⟩
  · refine holAt_trace (f := fun e => ev e r) hc.covering (fun e => ?_) (fun e => ?_) m (hc.finite_fiber _)
    · have : HolIsoAt l e :=
        ((hq' _).postcomp_iff hl.continuousAt).mp (hw.symm ▸ p.holIsoAt_pt e)
      exact this.holImmersionAt
    · exact (Sp.regAt_toRingHom_apply _ r).comp
        ((Y.X.toSpecΓ.regAt_pt _).comp regAt_subtype_val)
  · let : Fintype (Pfiber l m) := (hc.finite_fiber _).fintype
    dsimp only [τ]
    rw [← mem_algebraicClosure_iff, finsum_eq_sum_of_fintype]
    refine sum_mem fun e _ => mem_algebraicClosure_iff.mpr (alg_ev p _ _ ?_ _)
    rw [← hw, Function.comp_apply, show l _ = _ from e.property]
    exact hK
  · have e₁ : τ (l y) = ev y r := by
      apply finsum_eq_single _ (⟨y, rfl⟩ : Pfiber l (l y))
      intro z h
      exact h0 _ (by rw [← hw]; exact congrArg q z.property) (fun e => h (Subtype.ext e))
    by_contra hn
    have e₂ : τ m = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      rintro ⟨z, hz : l _ = _⟩
      exact h0 _ (by rw [← hw]; exact (congrArg q hz).trans hm)
        (fun e => hn (hz.symm.trans (congrArg l e)))
    exact hr (by rw [← e₁, ← he, e₂])

universe u
public lemma _root_.OAI.NumberTheory.Transcendence.Curves.FinCovering.surjective
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] [Nonempty A] [PreconnectedSpace B]
    {q : A → B} (h : FinCovering q) : Function.Surjective q :=
  range_eq_univ.mp (IsClopen.eq_univ
    ⟨h.proper.isClosedMap.isClosed_range, h.covering.isOpenMap.isOpen_range⟩ (range_nonempty _))

variable {M : Type} [TopologicalSpace M] {U V : SFT (Sp k)}

/-- An algebraization exists. -/
@[expose] public def AlgebraizesCover (f : M → X.pt s) : Prop :=
  ∃ (Y : SFT (Sp k)) (p : Y ⟶ X) (e : M ≃ₜ Y.pt s),
    IsFinite p.hom ∧ Etale p.hom ∧ p.pt ∘ e = f

/-- The connected finite RET conclusion for X. -/
@[expose] public def HasRET (X : SFT (Sp k)) (s : (Sp k).pt ℂ) : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    (f : M → X.pt s), FinCovering f → AlgebraizesCover f

variable [Connectivity] [IsAlgClosed k] [Countable k] [ConnectedSpace M]
  [Smooth X.π] [PreconnectedSpace X.X] {f : M → X.pt s}

private lemma via_projection (hf : FinCovering f)
    (i : U ⟶ X) [IsOpenImmersion i.hom] [Nonempty U.X]
    (j : U ⟶ V) [IsFinite j.hom] [Etale j.hom] [IsAffine V.X]
    (hd : let S := f ⁻¹' range i.pt
          ∀ [ConnectedSpace S] (q : S → U.pt s), (∀ m, i.pt (q m) = f m) →
            FinCovering (j.pt ∘ q) →
            ∃ (Y : SFT (Sp k)) (p : Y ⟶ V) (l : Y.pt s → S),
              IsFinite p.hom ∧ Etale p.hom ∧ Nonempty Y.X ∧
              Continuous l ∧ (j.pt ∘ q) ∘ l = p.pt) :
    AlgebraizesCover f := by
  let := Plots.induced f
  have hhol := holIsoAt_induced hf.covering.isLocalHomeomorph
  have : CManifold M := ⟨fun m => ⟨_, (hhol m).hasDim_iff.mpr (X.π.hasDim_an _)⟩⟩
  have := Covering.t2Space hf.covering
  have : PreconnectedSpace (X.pt s) := (Connectivity.preconn_iff _ _).mpr inferInstance
  let S := f ⁻¹' range i.pt
  have hi := i.isOpenEmbedding_pt s
  have ho : IsOpen S := hi.isOpen_range.preimage hf.covering.continuous
  have hL : HolLarge S := by
    have hh (m) := (hhol m).holAt.subtype_val
    have hj := i.hom.isOpenMap.isOpen_range
    rw [show S = {m | (f m).val.support ∈ range i.hom} from
      Set.ext fun m => i.mem_range_analytic_pt _]
    apply HolLarge.scheme_preimage hh hj
    obtain ⟨z, hz, h⟩ := exists_generic_support hh
    obtain ⟨y, _⟩ := SFT.exists_ratPt_mem (X := U) univ_nonempty isOpen_univ.isLocallyClosed
    obtain ⟨m, hm⟩ := hf.surjective (i.pt (U.ratMap s y))
    exact h _ hj ((hz m).mem_open hj ((i.mem_range_analytic_pt _).mp ⟨_, hm.symm⟩))
  let e := hi.isEmbedding.toHomeomorph
  let q : S → U.pt s := e.symm ∘ restrictPreimage _ f
  have hq : FinCovering q :=
    (FinCovering.of_proper e.symm.isProperMap e.symm.isLocalHomeomorph).comp (hf.restrictPreimage _)
  have hqe (m) : i.pt (q m) = f m :=
    congrArg Subtype.val (e.apply_symm_apply (restrictPreimage _ f m))
  have hqhol (m) : HolIsoAt (j.pt ∘ q) m := by
    apply (j.holIsoAt_pt _).comp
    apply ((i.holIsoAt_pt _).postcomp_iff hq.covering.continuous.continuousAt).mp
    rw [show i.pt ∘ q = f ∘ Subtype.val from funext hqe]
    exact (hhol _).comp (.subtype_val (ho.mem_nhds m.property))
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hL.connected
  have hc := j.finCovering_pt.comp hq
  obtain ⟨Y, p, l, h₁, h₂, h₃, hl, hw⟩ := hd q hqe hc
  obtain ⟨τ, x, hτ, ha, hs⟩ := separator_of_dominated hc hqhol p hl hw
  refine algebraize_of_separator hhol hf.proper ho hL hτ (fun m => ha m _ ?_) x ?_ ?_
  · rw [← hqe m]
    apply (pt.evalField_pt_le j.hom (q m).val).trans
    change ((q m).val.evalField : Set ℂ) ⊆ ((i.hom.pt (q m).val).evalField : Set ℂ)
    rw [pt.coe_evalField, pt.coe_evalField, pt.range_eval_pt]
  · intro m he
    exact ⟨q x, (hqe x).trans he.symm⟩
  · intro m he
    apply hs
    exact congrArg j.pt (hi.injective ((hqe m).trans (he.trans (hqe x).symm)))

/-- Domination on an affine open suffices. -/
public lemma algebraizesCover_of_domination (hf : FinCovering f)
    (i : U ⟶ X) [IsOpenImmersion i.hom] [IsAffine U.X]
    (p : Y ⟶ U) [IsFinite p.hom] [Etale p.hom] [Nonempty Y.X]
    {l : Y.pt s → M} (hl : Continuous l)
    (hw : ∀ y, f (l y) = i.pt (p.pt y)) :
    AlgebraizesCover f := by
  have : Nonempty U.X := Nonempty.map p.hom inferInstance
  refine via_projection hf i (𝟙 U) ?_
  intro S _ q hq _
  have hl' (y) : l y ∈ S := ⟨_, (hw y).symm⟩
  refine ⟨Y, p, fun y => ⟨l y, hl' y⟩, inferInstance, inferInstance, inferInstance,
    hl.subtype_mk _, funext fun y => ?_⟩
  rw [Function.comp_apply, Function.comp_apply]
  simp
  exact (i.isOpenEmbedding_pt s).injective ((hq _).trans (hw y))

/-- Transfer finite RET along an open subset and finite étale projection. -/
public lemma HasRET.of_projection (h : HasRET V s)
    (i : U ⟶ X) [IsOpenImmersion i.hom] [Nonempty U.X]
    (j : U ⟶ V) [IsFinite j.hom] [Etale j.hom] [IsAffine V.X] :
    HasRET X s := by
  intro N _ _ g hg
  apply via_projection hg i j
  intro S _ q _ hq
  obtain ⟨Y, p, e, hp, he, hw⟩ := h _ hq
  exact ⟨Y, p, e.symm, hp, he, ⟨(e (Classical.ofNonempty : S)).val.support⟩,
    e.symm.continuous, by rw [← hw]; ext y : 1; simp⟩

end OAI.NumberTheory.Transcendence.Analytic
