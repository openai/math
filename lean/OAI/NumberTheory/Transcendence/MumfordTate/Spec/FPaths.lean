module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FChart
public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Fields.TopAuto
import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

/-! # Specialization of étale paths

Over a specialization chart we need two generation facts: decomposition at
the generic point, and generation by loops + decomposition at the anchor.

Reuse the finite Galois theory of Deep.Lisse. For the latter, follow
Deep.Lisse.ArchPath (which considers curves), now using clopen comparison
for arbitrary finite type schemes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Chart

open CategoryTheory AlgebraicGeometry EtSite Site Curves

variable {r : ℕ} (c : Chart r)

abbrev gp (x : c.U) := Scheme.GeomPt.of (Sp.map (c.ev x))
abbrev GroupAt (x : c.U) := EtPath (c.gp x) (c.gp x)

abbrev decEmb (x : c.U) (σ : ℂ ≃+* ℂ) (h : ∀ b, σ (c.ev x b) = c.ev x b) :
    EtEmbedding (c.gp x) (c.gp x) :=
  ⟨σ.toRingHom, by
    change Sp.map _ ≫ Sp.map (c.ev x) = _
    rw [← Sp.map_comp, show σ.toRingHom.comp (c.ev x) = c.ev x from RingHom.ext h]⟩

lemma gp_rv (x : c.U) : (c.gp x).rv = c.ev x := Sp.pre_map _

private lemma fixed_integral {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (u : R →+* ℂ) (hu : Function.Injective u) (z : ℂ) (hz : u.IsIntegralElem z)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ b, σ (u b) = u b) → σ z = z) :
    ∃ b, u b = z := by
  let K := FractionRing R
  let i : K →+* ℂ := IsFractionRing.lift hu
  have hi (b) : i (algebraMap R _ b) = u b := IsFractionRing.lift_algebraMap _ _
  let : Algebra K ℂ := i.toAlgebra
  have : CharZero K := CharZero.of_module ℂ
  obtain ⟨w,rfl⟩ := (Fields.fixed_iff K z).mp fun σ =>
    h σ.toRingEquiv (fun b => by rw [← hi]; exact σ.commutes _)
  have hw : (algebraMap R K).IsIntegralElem w := by
    apply RingHom.IsIntegralElem.of_map i.injective
    rw [show i.comp (algebraMap R K) = u from RingHom.ext hi]
    exact hz
  obtain ⟨b,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hw
  exact ⟨b,(hi b).symm⟩

/-- The decomposition group at a generic point has dense image. -/
lemma dense_dec (x : c.U) (hx : Function.Injective (c.ev x)) (H : Subgroup (c.GroupAt x))
    (h : ∀ σ hf, (c.decEmb x σ hf).path ∈ H) :
    Dense (H : Set (c.GroupAt x)) := by
  refine EtSite.dense H ?_
  intro A _ _ _ _ s hs
  have hu : ((c.gp x).rv : c.R →+* ℂ) = c.ev x := Sp.pre_map _
  let := (c.ev x).toAlgebra
  let f : A →ₐ[c.R] ℂ := Sol.equivAlgHom (s.ofEq hu)
  let i := Algebra.ofId c.R ℂ
  have hm (a : A) : f a ∈ i.range := by
    refine fixed_integral (c.ev x) hx (f a) ((Algebra.IsIntegral.isIntegral a).map f)
      (fun σ hf => ?_)
    exact ((c.decEmb x σ hf).path_trSol s a).symm.trans
      (DFunLike.congr_fun (hs _ (h σ hf)) a)
  let e := AlgEquiv.ofInjective i hx
  refine ⟨e.symm.toAlgHom.comp (f.codRestrict _ hm), Sol.ext fun a => ?_⟩
  exact (RingHom.congr_fun hu _).trans
    (congrArg Subtype.val (e.apply_symm_apply ⟨_, hm a⟩))

private lemma indicator {K B : Type} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (i : K →+* ℂ) (U : Set (Sol i B)) (h : IsClopen U) :
    ∃ e : B, IsIdempotentElem e ∧ ∀ z : Sol i B, z e ≠ 0 ↔ z ∈ U := by
  let π := Sp.map (algebraMap K B)
  have : LocallyOfFiniteType π := (HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr ‹_›)
  obtain ⟨V,hV,w⟩ := π.clopen_of_an (Sp.pt i)
    (h.preimage (Sol.ptHomeo i B).symm.continuous)
  obtain ⟨e,he,rfl⟩ := PrimeSpectrum.isClopen_iff.mp hV
  refine ⟨_,he, fun z => ?_⟩
  rw [← (Sol.ptHomeo i B).symm_apply_apply z]
  rw [← Set.mem_preimage, ← w, (Sol.ptHomeo i B).symm_apply_apply z]
  change _ ↔ z.pt.support ∈ PrimeSpectrum.basicOpen _
  rw [Sp.complex_support_mem, Sol.toRingHom_pt]
  rfl

variable [EtaleAnFacts]

abbrev path {x y : c.U} (p : πpath x y) : EtPath (c.gp x) (c.gp y) :=
  Arch.path c.base p

private def homeo : c.U ≃ₜ (Sp c.R).pt ℂ where
  toFun := c.base
  invFun x := c.loc x.toRingHom
  left_inv x := by
    change c.loc (Sp.pt _).toRingHom = _
    rw [Sp.toRingHom_pt, loc_ev]
  right_inv x := by
    change Sp.pt (c.ev _) = _
    rw [ev_loc, Sp.pt_toRingHom]
  continuous_toFun := c.base.continuous
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ =>
    Sp.continuous_toRingHom_apply _ _) _

variable {A : Type} [CommRing A] [Algebra c.R A]

private def proj : C((Sp A).pt ℂ, c.U) :=
  ⟨_, c.homeo.symm.continuous.comp (Sp.map (algebraMap c.R A)).continuous_pt⟩

private def universal (z : (Sp A).pt ℂ) : Sol (c.gp (c.proj z)).rv A :=
  ⟨z.toRingHom, fun b => by
    rw [gp_rv]
    change _ = c.ev (c.loc (((Sp.map _).pt z).toRingHom)) b
    rw [ev_loc, Sp.map_pt, Sp.toRingHom_pt]
    rfl⟩

omit [EtaleAnFacts] in
private lemma proj_eq {x : c.U} (s : Sol (c.gp x).rv A) :
    c.proj s.pt = x := by
  change c.loc (((Sp.map _).pt s.pt).toRingHom) = _
  rw [Sp.map_pt, Sp.toRingHom_pt, Sol.toRingHom_pt,
    show s.toRingHom.comp (algebraMap c.R A) = (c.gp x).rv from RingHom.ext s.commutes, gp_rv, loc_ev]

omit [EtaleAnFacts] in
private lemma univRec {motive : (x : c.U) → Sol (c.gp x).rv A → Prop}
    (step : ∀ z, motive _ (c.universal z)) (x s) : motive x s := by
  obtain ⟨w,hw⟩ : ∃ w : (Sp A).pt ℂ, s.pt = w := ⟨_,rfl⟩
  have e : x = c.proj w := by rw [← hw]; exact (c.proj_eq s).symm
  subst x
  have e : s = c.universal w := Sol.ext (RingHom.congr_fun
    ((Sol.toRingHom_pt s).symm.trans (congrArg Scheme.pt.toRingHom hw)))
  exact e.symm ▸ step w

omit [EtaleAnFacts] in
private lemma universal_pt (z : (Sp A).pt ℂ) : (c.universal z).pt = z :=
  Sp.pt_toRingHom z

variable [Algebra.Etale c.R A] [Module.Finite c.R A]

private lemma joined_arch {x y : c.U} (s : Sol (c.gp x).rv A) (t : Sol (c.gp y).rv A)
    (h : Joined s.pt t.pt) :
    ∃ p : πpath x y, (c.path p).trSol s = t := by
  induction x,s using univRec with | _ w =>
  induction y,t using univRec with | _ z =>
  rw [universal_pt, universal_pt] at h
  refine ⟨(Path.Homotopic.Quotient.mk h.some).map c.proj, ?_⟩
  rw [path, Arch.path_map]
  exact Arch.path_trSol (c.base.comp c.proj) (.mk h.some) c.universal
    (Sp.continuous_toRingHom_apply A)


private abbrev aq : (Sp c.R).GeomPt :=
  Scheme.GeomPt.of (Sp.map ((algebraMap ℚ qbar).comp c.rat))

private abbrev incl : EtEmbedding c.aq (c.gp c.a) :=
  ⟨algebraMap qbar ℂ, by
    change Sp.map _ ≫ Sp.map _ = Sp.map (c.ev c.a)
    rw [← Sp.map_comp, ev_a, ← RingHom.comp_assoc,
      Subsingleton.elim ((algebraMap qbar ℂ).comp _) (algebraMap ℚ ℂ)]⟩

private abbrev projGal : EtPath c.aq c.aq →* GQ :=
  gal (Sp.map (algebraMap ℚ c.R))

private def restrictQ (g : c.GroupAt c.a) : EtPath c.aq c.aq :=
  (c.incl.path.trans g).trans c.incl.path.symm

open TensorProduct in
private lemma joined_kernel (g : c.GroupAt c.a) (hg : c.projGal (c.restrictQ g) = 1)
    (s : Sol (c.gp c.a).rv A) :
    Joined s.pt (g.trSol s).pt := by
  let : Algebra ℚ A := ((algebraMap c.R A).comp (algebraMap ℚ c.R)).toAlgebra
  have : Algebra.FiniteType ℚ A := Algebra.FiniteType.trans (S := c.R)
    inferInstance inferInstance
  have : LocallyPathConnectedSpace ((Sp A).pt ℂ) := by
    have : LocallyPathConnectedSpace c.U := c.openU.locallyPathConnectedSpace
    have : LocallyPathConnectedSpace ((Sp c.R).pt ℂ) :=
      c.homeo.symm.isOpenEmbedding.locallyPathConnectedSpace
    have : Etale (Sp.map (algebraMap c.R A)) := EtSite.sp_etale
    exact Covering.locallyPath_of_localHomeomorph
      (EtaleAnFacts.isLocalHomeomorph_pt (Sp.map (algebraMap c.R A)))
  let i := algebraMap qbar ℂ
  let z (t : Sol c.aq.rv A) : Sol (RingHom.id qbar) (qbar ⊗[ℚ] A) :=
    Sol.extendTensor (Sol.mk t.toRingHom
      (RingHom.congr_fun (Subsingleton.elim (t.toRingHom.comp (algebraMap ℚ A)) _)))
  have tz (t) (a) : z t (1 ⊗ₜ a) = t a := by
    unfold z; rw [Sol.extendTensor_tmul, map_one, one_mul]; rfl
  let f (u : Sol i (qbar ⊗[ℚ] A)) := u.restrictTensor.pt
  have cf : Continuous f := Sp.continuous_pt_iff.mpr fun _ => Sol.continuous_apply _
  obtain ⟨e,he,w⟩ := indicator i _ ((IsClopen.pathComponent s.pt).preimage cf)
  have iff (t) : i (z t e) ≠ 0 ↔ Joined s.pt (c.incl.path.trSol t).pt := by
    let u := (z t).map i
    have eq : f u = (c.incl.path.trSol t).pt :=
      congrArg Sp.pt (RingHom.ext (fun a =>
        (congrArg i (tz t a)).trans (c.incl.path_trSol t a).symm))
    rw [← eq]
    exact w u
  obtain ⟨t,rfl⟩ := c.incl.path.trSol.surjective s
  have hx := (iff t).mpr (Joined.refl _)
  have same := trSol_tensor_idem hg t (z t).toRingHom (z _).toRingHom (tz t) (tz _)
    (fun b => ((z _).commutes b).trans ((z _).commutes b).symm) e he
  change z ((c.restrictQ g).trSol t) e = z t e at same
  rw [← same, iff, restrictQ] at hx
  simpa [FPath.trans_assoc, FPath.trSol_trans] using hx

private def loops : Subgroup (c.GroupAt c.a) where
  carrier := Set.range c.path
  one_mem' := ⟨.refl _, Arch.path_refl c.base⟩
  mul_mem' := by rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨q.trans p, Arch.path_trans _ _ _⟩
  inv_mem' := by rintro _ ⟨p,rfl⟩; exact ⟨p.symm, Arch.path_symm _ _⟩

private def res : c.GroupAt c.a →* GQ where
  toFun g := c.projGal (c.restrictQ g)
  map_one' := by simpa [restrictQ, FPath.one_def] using map_one c.projGal
  map_mul' g k := by
    rw [← map_mul]
    congr 1
    simp only [restrictQ, FPath.mul_def, FPath.trans_assoc]
    rw [← FPath.trans_assoc _ c.incl.path, FPath.symm_trans, FPath.refl_trans]

omit [EtaleAnFacts] in
lemma a_fix (σ : ℂ ≃+* ℂ) : ∀ b, σ (c.ev c.a b) = c.ev c.a b := by
  rw [ev_a]
  exact fun b => RingHom.congr_fun (Subsingleton.elim
    (σ.toRingHom.comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ)) (c.rat b)

omit [EtaleAnFacts] in
private lemma res_a (σ : ℂ ≃+* ℂ) (b : qbar) :
    (c.res (c.decEmb c.a σ (c.a_fix σ)).path b : ℂ) = σ b := by
  let e := c.decEmb c.a σ (c.a_fix σ)
  let d := Sp.map (algebraMap ℚ c.R)
  have h := inc_trans_embedding d (c.restrictQ e.path) c.incl
  have w : (c.restrictQ e.path).trans c.incl.path = (e.comp c.incl).path := by
    simp [restrictQ, FPath.trans_assoc, EtEmbedding.comp_path]
  rw [w, inc_eq d _ ((e.comp c.incl).push d) ((e.comp c.incl).sendPath_path d)] at h
  change (gal d (c.restrictQ e.path) b : ℂ) = _
  rw [gal_apply]
  exact RingHom.congr_fun h.symm b

/-- Arithmetic loops are products of decomposition elements at the rational
anchor and elements of the closure of geometric loops. -/
lemma generate (g : c.GroupAt c.a) :
    ∃ σ : ℂ ≃+* ℂ,
      (c.decEmb c.a σ (c.a_fix σ)).path⁻¹ * g ∈ closure (Set.range c.path) := by
  obtain ⟨σ,hσ⟩ := Fields.exists_extend_qbar (c.res g)
  have he : c.res (c.decEmb c.a σ.toRingEquiv (c.a_fix _)).path = c.res g :=
    AlgEquiv.ext fun b => Subtype.ext ((c.res_a _ b).trans (hσ b))
  refine ⟨σ.toRingEquiv, EtSite.mem_closure c.loops _ ?_⟩
  intro B _ _ _ _ s hs
  obtain ⟨p,hp⟩ := c.joined_arch s _ (c.joined_kernel (_⁻¹ * g)
    (show c.res _ = 1 by rw [map_mul,map_inv,he,inv_mul_cancel]) s)
  exact hp.symm.trans (hs _ ⟨p,rfl⟩)

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Chart
