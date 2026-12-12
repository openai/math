module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Projection
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Conservation
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Localization
public import OAI.NumberTheory.Transcendence.Geo.PD.ThomAPI
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Construct
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots
import OAI.NumberTheory.Transcendence.Geo.An.AffSpace

/-! # Specialization on a patch -/

@[expose] public section
noncomputable section

open CategoryTheory TopologicalSpace Set Filter Topology
open OAI.NumberTheory.Transcendence Betti Conservation Analytic

namespace AlgebraicGeometry.SFT

variable {k : Type} [Field k] {X L : SchFT k} (s : (Sp k).pt ℂ)
  {Z : Closeds X.X} {a : ℕ} (R : Type) [CommRing R]

lemma range_redImm_an :
    range ((X.redImm Z).an s) = X.anSet s Z :=
  (X.redImm Z).range_an_eq s (range_redImm ..)

lemma RedThom.pure [AnRegular] (h : X.RedThom Z a) :
    PureSupport a (X.anSet s Z) := by
  rw [← range_redImm_an]
  exact h.pureSupport s

lemma toSuppSub_theta (h : X.RedThom Z a) :
    toSuppSub (h.theta s R) = theta R a (X.anSet s Z) := by
  apply toSuppSub.symm.injective
  rw [LinearEquiv.symm_apply_apply, ThomPair.theta, TruePair.supportEquiv,
    toSuppSub, LinearEquiv.symm_symm]
  let F (S : Set (X.pt s)) (e : range ((X.complImm Z).an s) = Sᶜ) :=
    subEquiv R _ _ ((X.complImm Z).isEmbedding_an s) e _ (theta R a S)
  have aux {S T} (eq : S = T) (es et) : F S es = F T et := by subst S; rfl
  exact aux (range_redImm_an _) _ _

lemma projects (f : X ⟶ L) [Etale (X.redImm Z ≫ f).hom] :
    Projects (X.anSet s Z) (f.an s) := by
  rw [← range_redImm_an]
  let i := X.redImm Z
  have hi (x) : HolIsoAt (f.an s ∘ i.an s) x := by
    change HolIsoAt ((f.an s).comp _) x
    rw [← comp_an]
    exact (i ≫ f).hom.holIsoAt_an (i ≫ f).over x
  have he : HolEmbedding (i.an s) :=
    ⟨fun x => HolImmersionAt.of_comp (g := ⇑(f.an s)) (f.regAt_pt _) (i.regAt_pt _)
      (hi x).holImmersionAt, i.isEmbedding_an s⟩
  intro t
  obtain ⟨x,rfl⟩ := he.isEmbedding.toHomeomorph.surjective t
  exact (he.holIsoAt_range x).comp_iff.mp (hi x)

namespace Family

abbrev D (L : SchFT k) (n : ℕ) (s : (Sp k).pt ℂ) :=
  L.cylinder.anSet s (faceDiv L n).support

lemma arc_face (n : ℕ) (y : L.pt s) :
    Arc ((L.face n).pt y) (D L n s) := by
  let x := (L.face n).pt y
  let e := (prodPtHomeo L _ s).trans
    ((Homeomorph.refl _).prodCongr (affSpacePtHomeo Unit s))
  have ef (t) : (e ((L.face n).pt t)).1 = t := by
    change (fst _ _).pt ((L.face n).pt t) = t
    rw [← pt_comp, face_fst, pt_id]
  let g : C(ℂ, L.cylinder.pt s) :=
    ⟨fun z => e.symm (y,fun i => (e x).2 i + z), by fun_prop⟩
  have eg z : e (g z) = (y,fun i => (e x).2 i + z) := e.apply_symm_apply _
  refine ⟨g,e.injective ?_, fun z hz => ?_⟩
  · rw [eg]
    exact Prod.ext (ef y).symm (funext fun i => add_zero _)
  · obtain ⟨t,ht⟩ := ((L.face n).range_an_eq s (range_face L n)).ge hz
    change (L.face n).pt t = _ at ht
    obtain rfl : t = y := by rw [← ef t, ht, eg]
    exact add_eq_left.mp (congrArg (fun p => p.2 ()) ((eg z).symm.trans (congrArg e ht.symm)))

lemma cyl_coord (ℓ : X ⟶ L) (z : X.pt s → Cn a) (x : X.cylinder.pt s)
    (h : HolIsoAt (fun u => (z u, ℓ.pt u)) ((fst _ _).pt x)) :
    HolIsoAt (fun v => (z ((fst _ _).pt v), (cyl ℓ).pt v)) x := by
  let B := affSpace Unit (Sp k)
  let e := prodPtHomeo X B s
  let d := prodPtHomeo L B s
  have h₁ : HolIsoAt e x := .ofHomeomorph _ (regAt_prodPtHomeo _) (regAt_prodPtHomeo_symm _)
  have h₂ := (h.prodMap (z := (snd _ _).pt x) .id).comp (f := ⇑e) h₁
  let g := Homeomorph.prodAssoc (Cn a) (L.pt s) (B.pt s)
  have hg (v) : HolIsoAt g v := .ofHomeomorph _
    (regAt_fst.fst.prodMk (regAt_fst.snd.prodMk regAt_snd))
    ((regAt_fst.prodMk regAt_snd.fst).prodMk regAt_snd.snd)
  have h₃ : HolIsoAt (fun v => (z ((fst _ _).pt v), (ℓ.pt ((fst _ _).pt v), (snd _ _).pt v))) x :=
    (hg _).comp h₂
  have hd (v) : HolIsoAt d.symm v := .ofHomeomorph _ (regAt_prodPtHomeo_symm _)
    (regAt_prodPtHomeo _)
  refine (HolIsoAt.comp (g := Prod.map id d.symm) ?_ h₃).congr ?_
  · exact HolIsoAt.id.prodMap (hd _)
  refine .of_forall fun v => Prod.ext rfl (d.symm_apply_eq.mpr ?_)
  rw [prodPtHomeo_apply, ← pt_comp (cyl ℓ), ← pt_comp (cyl ℓ), cyl_fst,cyl_snd,pt_comp]

namespace CountData

variable {p : X.Family a} {n : ℕ} {t : X.CycleTest a (p.suppFace n)}
  {ℓ : t.U ⟶ L} {m : ℕ} (b : p.CountData n t ℓ m)

abbrev F := t.U.openSub b.cut
abbrev f : b.F ⟶ t.U.cylinder := b.cutImm ≫ t.U.face n
abbrev π : b.F ⟶ L := b.cutImm ≫ ℓ
abbrev S := b.f.preclosed (p.suppT n t)

lemma S_eq : b.S = b.cutImm.preclosed t.W := by
  rw [S,f,preclosed_comp,pre_suppT]

lemma square : b.f ≫ cyl ℓ = b.π ≫ L.face n := by
  rw [f, Category.assoc, face_cyl, π, Category.assoc]

lemma mem_O (x : b.F.X) : b.f.hom x ∈ b.O := x.property

lemma counts (x : b.F.pt s) (hx : x ∈ b.F.anSet s b.S) :
    ∃ U ∈ 𝓝 (b.f.pt x), Counts (cyl ℓ).pt (t.U.cylinder.anSet s (p.suppT n t))
      (b.f.pt x) (D L n s) m U := by
  let j := p.j n t
  have hr : range (j.an s) = _ := range_redImm_an s
  obtain ⟨y,hy⟩ := hr.ge (show b.f.pt x ∈ _ from hx)
  have ey : j.hom y.val.support = b.f.hom x.val.support :=
    congrArg (fun z => z.val.support) hy
  rw [← hy]
  apply exists_counts (j.isEmbedding_an s) hr
  have h : (cyl ℓ).pt ∘ j.an s = (p.projT n t ℓ).pt :=
    funext fun _ => (pt_comp ..).symm
  rw [h]
  refine b.count y (ey.symm ▸ b.mem_O _) ?_
  rw [projT, comp_hom, Scheme.Hom.comp_apply, ey, ← Scheme.Hom.comp_apply,
    ← comp_hom, square]
  exact (range_face ..).le ⟨_,rfl⟩

lemma cover (x : b.F.pt s) :
    ∀ᶠ v in 𝓝 (b.f.pt x), (cyl ℓ).pt v ∉ D L n s → v ∈ range (b.openImm.an s) := by
  have hx : b.f.pt x ∈ t.U.cylinder.anSet s b.O := b.mem_O _
  filter_upwards [(isOpen_anSet s b.O.isOpen).mem_nhds hx] with v hv h
  rw [Hom.range_an, openImm, openImm_hom, Scheme.Opens.range_ι]
  exact ⟨hv, fun h' => h ((mem_faceDiv ℓ n _).mpr h')⟩

lemma etale_S [Etale (t.incl ≫ ℓ).hom] :
    Etale (b.F.redImm b.S ≫ b.π).hom := by
  obtain ⟨v,h⟩ := b.cutImm.red_sq (Z := t.W) rfl
  have : IsOpenImmersion v.hom :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_hom h) inferInstance
  rw [b.S_eq, π, h.w_assoc, comp_hom]
  infer_instance

lemma redThom : b.F.RedThom b.S a := by
  rw [b.S_eq]
  exact b.cutTest.thom

variable [AnRegular] [Smooth L.π]

lemma coords [Etale (t.incl ≫ ℓ).hom] (x : b.F.pt s) (hx : x ∈ b.F.anSet s b.S) :
    ∃ z : t.U.cylinder.pt s → Cn a, z (b.f.pt x) = 0 ∧
      HolIsoAt (fun v => (z v, (cyl ℓ).pt v)) (b.f.pt x) ∧
      HolIsoAt (fun v => (z (b.f.pt v), b.π.pt v)) x := by
  rw [b.S_eq] at hx
  have hp : Projects (t.U.anSet s t.W) ℓ.pt := projects s ℓ
  obtain ⟨w,hw0,hw⟩ := hp.exists_coord (t.thom.pure s) (x := b.cutImm.pt x)
    hx (ℓ.regAt_pt _) (L.π.hasDim_an _)
  have e (v : b.F.pt s) : (fst _ _).pt (b.f.pt v) = b.cutImm.pt v := by
    rw [← pt_comp, f, Category.assoc, face_fst, Category.comp_id]
  refine ⟨fun v => w ((fst _ _).pt v), by simp only [e,hw0], cyl_coord s ℓ _ _ (by rwa [e]), ?_⟩
  simp only [e,π,pt_comp b.cutImm ℓ]
  exact hw.comp (b.cutImm.hom.holIsoAt_an b.cutImm.over _)

variable [Smooth X.π]

lemma analyticGood {c : t.U.cylinder.suppH s R (p.suppT n t) (2*a)}
    (hc : b.openImm.pullSupp le_rfl c = b.goodTest.thom.theta s R) :
    Good a (cyl ℓ).pt (t.U.cylinder.anSet s (p.suppT n t)) (toSuppSub c)
      (b.openImm.an s) where
  embed := b.openImm.isEmbedding_an s
  iso := b.openImm.hom.holIsoAt_an b.openImm.over
  pure := b.goodTest.thom.pure s
  projects := by
    have := b.etale_good
    have h := projects s (Z := b.supp) (b.openImm ≫ cyl ℓ)
    rw [comp_an] at h
    exact h
  eq := (b.openImm.toSuppSub_pullSupp le_rfl c).symm.trans
    ((congrArg toSuppSub hc).trans (toSuppSub_theta ..))

lemma analytic_eq [Purity] [Etale (t.incl ≫ ℓ).hom]
    {c : t.U.cylinder.suppH s R (p.suppT n t) (2*a)}
    (hc : b.openImm.pullSupp le_rfl c = b.goodTest.thom.theta s R) :
    b.f.pullSupp le_rfl c = m • b.redThom.theta s R := by
  have := b.etale_S
  apply toSuppSub.injective
  rw [Hom.toSuppSub_pullSupp, map_nsmul, toSuppSub_theta]
  refine (b.analyticGood s R hc).specialize (b.f.an s) b.π.pt (L.face n).pt ?_
    (b.redThom.pure s) (projects s (Z := b.S) b.π) (b.coords s) (b.counts s) (arc_face s n)
    (fun x _ => b.cover s x)
  intro x
  change (cyl ℓ).pt (b.f.pt x) = _
  rw [← pt_comp,square,pt_comp]

omit [AnRegular] [Smooth X.π] in
private lemma transport {Y : SchFT k} {f₁ f₂ : X ⟶ Y} (e : f₁ = f₂)
    {W : Closeds Y.X} {c : Y.suppH s R W (2*a)}
    (h₁ : X.RedThom (f₁.preclosed W) a)
    (h₂ : X.RedThom (f₂.preclosed W) a)
    (eq : f₁.pullSupp le_rfl c = m • h₁.theta s R) :
    f₂.pullSupp le_rfl c = m • h₂.theta s R := by
  subst f₁; exact eq

lemma cut_eq [Purity] [Etale (t.incl ≫ ℓ).hom]
    {c : X.cylinder.suppH s R p.cycle.support (2*a)}
    (hc : b.goodTest.u.pullSupp le_rfl c = b.goodTest.thom.theta s R) :
    b.cutTest.u.pullSupp le_rfl ((X.face n).pullSupp le_rfl c) =
      m • b.cutTest.thom.theta s R := by
  have h := b.analytic_eq s R (c := (cyl t.u).pullSupp le_rfl c)
    (by rw [Hom.pullSupp_pullSupp]; exact hc)
  rw [Hom.pullSupp_pullSupp] at h ⊢
  have e : (b.f ≫ cyl t.u) = (b.cutImm ≫ t.u) ≫ X.face n := by
    rw [f, Category.assoc, face_cyl,Category.assoc]
  exact transport s R (c := c) e b.redThom b.cutTest.thom h

end CountData

attribute [local instance] smooth_cylinder
variable [Smooth X.π] (p : X.Family a) (n : ℕ)

lemma codim_suppFace : X.CodimGE a (p.suppFace n) :=
  (p.codim_face n).mono (p.support_faceIdeal n).ge

lemma specialize [Purity] [AnRegular] (τ : k →+* ℂ) :
    (X.face n).pullSupp le_rfl (p.cycle.bettiClass τ p.cycle.support) =
      (p.eval n).bettiClass τ (p.suppFace n) := by
  have := τ.charZero
  have h := p.codim_suppFace n
  apply h.ext_local
  intro x hx ha
  obtain ⟨t₀,hx₀⟩ := exists_cycleTest (h.maximal hx ha) ha
  obtain ⟨t,e,L,ℓ,_,_⟩ := t₀.exists_proj
  obtain ⟨m,-,hm,⟨b⟩⟩ := p.exists_countData n t ℓ
  have hmc : (p.eval n).coeff b.cutTest.x = m := hm
  refine ⟨b.cutTest, e.trans hx₀, ?_⟩
  rw [(p.eval n).isBettiClass_aux τ _ b.cutTest, hmc, natCast_zsmul]
  apply b.cut_eq _ ℤ
  rw [p.cycle.isBettiClass_aux τ _ b.goodTest, b.good_coeff, one_smul]

end Family
end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence

theorem CycleBettiKit.assemblyStep [Purity] [AnRegular] : CycleBettiKit where
  toCycleBettiBase := CycleBettiBase.assemblyStep
  codim_face p n := p.codim_suppFace n
  face p n τ := p.specialize n τ

end OAI.NumberTheory.Transcendence
