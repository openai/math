module

public import OAI.NumberTheory.Transcendence.Geo.SA.Points
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import Mathlib.Topology.Algebra.MvPolynomial
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-! # Semialgebraic geometry of complex points of schemes

We give the coordinates via sections on all opens, extended by zero.
All morphisms (without finiteness hypotheses) are then semialgebraic
over ∅. These coordinates pull back to give coordinates on relative
analytifications. We prove in `SA.an_space` that, in the separated
finite type case, the analytification over any point is a semialgebraic
space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Set Topology

namespace OAI.NumberTheory.Transcendence.Geo

variable {X Y S S' : Scheme.{0}} {k : Set ℝ} {T : Type*} [SACoord T]

/-- Real and imaginary parts of local sections, extended by zero. -/
instance : SACoord (X.pt ℂ) where
  isCoord f := ∃ (U : X.Opens) (s : Γ(X, U)) (c : ℂ → ℝ), SACoord.isCoord c ∧
    f = fun x => c (x.eval (X.rawOf U s))

namespace SA

section

variable {x : T → X.pt ℂ}

/-- Test semialgebraicity of a family of points on sections. -/
lemma pt_iff : SA k x ↔ ∀ (U : X.Opens) (s : Γ(X, U)),
    SA k (fun t => (x t).eval (X.rawOf U s)) := by
  rw [by_coord]
  constructor
  · intro h U s
    refine by_coord.mpr fun c hc => ?_
    exact h (c := fun y => c (y.eval (X.rawOf U s))) ⟨U,s,c,hc,rfl⟩
  · rintro h _ ⟨U,s,c,hc,rfl⟩
    exact by_coord.mp (h U s) hc

@[sadef] lemma rawOf (hx : SA k x) (U : X.Opens) (s : Γ(X, U)) :
    SA k (fun t => (x t).eval (X.rawOf U s)) :=
  pt_iff.mp hx U s

lemma rawOf_neg {U : X.Opens} (s : Γ(X, U)) {p : X} (hp : p ∉ U) :
    X.rawOf U s p = 0 :=
  dite_eq_right hp

/-- Evaluation of a raw function is semialgebraic on its regular locus. -/
lemma eval_reg (hx : SA k x) {r : X.Raw} (h : ∀ t, X.RegAt (x t).support r) :
    SA k (fun t => (x t).eval r) := by
  let U : X.Opens := ⟨{p | X.RegAt p r}, isOpen_iff_mem_nhds.mpr fun p hp =>
    Scheme.RegAt.eventually hp⟩
  obtain ⟨s,hs⟩ := (show X.RegOn U r from fun _ => id).exists_section
  refine (hx.rawOf U s).congr fun t => (x t).eval_congr ?_
  have hm : (x t).support ∈ U := h t
  rw [X.rawOf_apply _ hm, hs]
@[sadef] lemma support (hx : SA k x) (U : X.Opens) :
    SA k (fun t => (x t).support ∈ U) := by
  refine ((hx.rawOf U 1).eq one).congr' fun t => ?_
  rw [Scheme.pt.eval_def]
  by_cases h : (x t).support ∈ U
  · rw [X.rawOf_apply _ h, map_one, map_one]
    exact iff_of_true rfl h
  · rw [rawOf_neg _ h, map_zero]
    exact iff_of_false zero_ne_one h

lemma support_open (hx : SA k x) {U : Set X} (hU : IsOpen U) :
    SA k (fun t => (x t).support ∈ U) :=
  hx.support ⟨U,hU⟩

lemma support_closed (hx : SA k x) {C : Set X} (hC : IsClosed C) :
    SA k (fun t => (x t).support ∈ C) :=
  (hx.support_open hC.isOpen_compl).not.congr' fun _ => not_not

lemma rawMap_rawOf (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) :
    f.rawMap (Y.rawOf U s) = X.rawOf (f ⁻¹ᵁ U) (f.app U s) := by
  funext p
  rw [f.rawMap_apply]
  by_cases h : f p ∈ U
  · have hm : p ∈ f ⁻¹ᵁ U := h
    rw [Y.rawOf_apply _ h, f.mapOs_germOs, X.rawOf_apply _ hm]
  · have hm : p ∉ f ⁻¹ᵁ U := h
    rw [rawOf_neg _ h, rawOf_neg _ hm, map_zero]

@[sadef] lemma pt (f : X ⟶ Y) : SA k (f.pt : X.pt ℂ → Y.pt ℂ) := by
  rw [pt_iff]
  intro U s
  simp only [Scheme.pt.eval_pt, rawMap_rawOf]
  exact self.rawOf ..

lemma pt_reflects (f : X ⟶ Y) [IsOpenImmersion f]
    (h : SA k (fun t => f.pt (x t))) : SA k x := by
  apply pt_iff.mpr
  intro U
  rw [← f.preimage_image_eq U]
  intro s
  obtain ⟨r,rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.app (f ''ᵁ U))).2 s
  simpa only [Scheme.pt.eval_pt, rawMap_rawOf] using h.rawOf _ r

@[sadef] lemma lift (hx : SA k x) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : ∀ t, (x t).support ∈ Set.range f) :
    SA k (fun t => (x t).lift f (h t)) := by
  apply pt_reflects f
  simpa only [Scheme.pt.pt_lift]

@[sadef] lemma restrict_pt (hx : SA k x) (U : X.Opens)
    (h : ∀ t, (x t).support ∈ U) :
    SA k (fun t => (x t).restrict U (h t)) :=
  hx.lift _ _

@[sadef] lemma mem_range_pt (hx : SA k x) (f : Y ⟶ X) [IsOpenImmersion f] :
    SA k (fun t => x t ∈ Set.range f.pt) := by
  simp only [Scheme.pt.mem_range_pt_iff]
  exact hx.support f.opensRange

end

@[sadef] lemma anOf {π : X ⟶ S} {s : S.pt ℂ} {π' : Y ⟶ S'} {s' : S'.pt ℂ} (f : X ⟶ Y)
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') :
    SA k (f.anOf h) :=
  subtype_iff.mpr ((pt f).comp self.val)

@[sadef] lemma anSq {π : X ⟶ S} {s : S.pt ℂ} {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (f : X ⟶ Y) (g : S ⟶ S') (w : f ≫ π' = π ≫ g) (hs : g.pt s = s') :
    SA k (f.anSq g w hs) :=
  anOf f _

@[sadef] lemma an {π : X ⟶ S} {s : S.pt ℂ} {π' : Y ⟶ S} (f : X ⟶ Y)
    (w : f ≫ π' = π) : SA k (f.an (s := s) w) :=
  anOf f _

@[sadef] lemma sft_pt {X Y : SFT S} {s : S.pt ℂ} (f : X ⟶ Y) :
    SA k (f.pt (s := s)) :=
  an f.hom f.over

/-! ## Affines -/

variable {A R : Type} [CommRing A] [CommRing R]

@[sadef] lemma toRingHom {x : T → (Sp A).pt ℂ} (hx : SA k x) (a : A) :
    SA k (fun t => (x t).toRingHom a) :=
  (hx.eval_reg (fun _ => Sp.regAt_raw a _)).congr fun _ => Sp.eval_raw ..

private lemma noeth [IsNoetherianRing A] {ι : Type*} (d : ι → A) :
    ∃ s : Finset ι, ∀ f : A →+* ℂ,
      (∀ i ∈ s, f (d i) = 0) → ∀ i, f (d i) = 0 := by
  classical
  obtain ⟨s,hs,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (IsNoetherian.noetherian (Ideal.span (Set.range d)))
  choose idx hidx using fun a : s => hs a.property
  refine ⟨s.attach.image idx, fun f h => ?_⟩
  have : Submodule.span A (Set.range d) ≤ RingHom.ker f := by
    rw [e, Submodule.span_le]
    intro a ha
    rw [← show d (idx ⟨a,ha⟩) = a from hidx _]
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_attach ..))
  exact fun i => this (Submodule.subset_span (mem_range_self i))

section

open Filter

private lemma basic (x : (Sp A).pt ℂ) (r : A) :
    x.support ∈ PrimeSpectrum.basicOpen r ↔ x.toRingHom r ≠ 0 := by
  rw [← Sp.pt_toRingHom x, Sp.toRingHom_pt]
  change (¬¬IsUnit (x.toRingHom r)) ↔ _
  simp

-- As in OAI.NumberTheory.Transcendence.Geo.An.Eval (private there)
private lemma fraction (x : Sp A) (a : (Sp A).Os x) :
    ∃ r s : A, IsUnit (Sp.raw s x) ∧ a * Sp.raw s x = Sp.raw r x := by
  let p : PrimeSpectrum A := x
  let B := (Spec.structureSheaf A).presheaf.stalk p
  have h (r) : Sp.raw r x = algebraMap A B r := Sp.raw_eq_germ r x
  obtain ⟨⟨r,s⟩,e⟩ := IsLocalization.surj p.asIdeal.primeCompl (show B from a)
  refine ⟨r,s,?_,?_⟩
  · rw [h]
    exact IsLocalization.map_units B s
  · rw [h,h]
    exact e

private lemma fraction_on_basic (f : (Sp A).Raw) (x : Sp A) (hx : (Sp A).RegAt x f) :
    ∃ d r s : A, x ∈ PrimeSpectrum.basicOpen d ∧
      ∀ y : (Sp A).pt ℂ, y.toRingHom d ≠ 0 →
        y.eval f = y.toRingHom r / y.toRingHom s := by
  obtain ⟨r,s,u,e⟩ := fraction x (f x)
  have he := (hx.mul (Sp.regAt_raw s x)).eventuallyEq (Sp.regAt_raw r x) e
  have hu := (Sp.regAt_raw s x).eventually_isUnit u
  obtain ⟨_,⟨d,rfl⟩,hx,h⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp (he.and hu)
  refine ⟨d,r,s,hx,fun y hy => ?_⟩
  obtain ⟨he',hu'⟩ := h ((basic y _).mpr hy)
  rw [← Sp.eval_raw, ← Sp.eval_raw]
  exact (eq_div_iff (show y.eval (Sp.raw s) ≠ 0 from (hu'.map y.evalOs).ne_zero)).mpr (by
    rw [← map_mul]; exact y.eval_congr he')

/-- Criterion for semialgebraicity with values in an affine: test global
coordinates. We need a noetherian condition on this family, so sections
on arbitrary opens can be evaluated using *finitely* many formulas. -/
lemma affine_pt {x : T → (Sp A).pt ℂ}
    (h : ∀ a, SA k (fun t => (x t).toRingHom a))
    (hn : ∀ {ι : Type} (d : ι → A), ∃ s : Finset ι, ∀ t,
      (∀ i ∈ s, (x t).toRingHom (d i) = 0) → ∀ i, (x t).toRingHom (d i) = 0) :
    SA k x := by
  apply pt_iff.mpr
  intro U u
  let f := (Sp A).rawOf U u
  let I := {p : Sp A // p ∈ U}
  choose d r s hd he using fun i : I =>
    fraction_on_basic f i.val ((Sp A).regOn_rawOf U u _ i.property)
  obtain ⟨F,hF⟩ := hn d
  have hz t (h : ∀ i ∈ F, (x t).toRingHom (d i) = 0) : (x t).eval f = 0 := by
    have hm : (x t).support ∉ U :=
      fun m => (basic (x t) _).mp (hd ⟨_,m⟩) (hF t h _)
    dsimp only [f]
    rw [Scheme.pt.eval_def, rawOf_neg _ hm, map_zero]
  let g : A → T → ℂ := fun a t => (x t).toRingHom a
  have hg : ∀ a, SA k (g a) := h
  refine of_iff (fun t z =>
    (∀ i ∈ F, g (d i) t ≠ 0 → z = g (r i) t / g (s i) t) ∧
    ((∀ i ∈ F, g (d i) t = 0) → z = 0)) (by sadef) ?_
  intro t z
  constructor
  · rintro rfl
    exact ⟨fun i _ => he i (x t), hz t⟩
  · rintro ⟨h1,h2⟩
    by_cases p : ∀ i ∈ F, g (d i) t = 0
    · exact (hz t p).trans (h2 p).symm
    · push Not at p
      obtain ⟨i,hi,hne⟩ := p
      exact (he i _ hne).trans (h1 i hi hne).symm

lemma affine_iff [IsNoetherianRing A] {x : T → (Sp A).pt ℂ} :
    SA k x ↔ ∀ a, SA k (fun t => (x t).toRingHom a) :=
  ⟨toRingHom, fun h => affine_pt h fun d =>
    (noeth d).imp fun _ h t => h (x t).toRingHom⟩

@[sadef] lemma sp_pt [IsNoetherianRing A] {x : T → A →+* ℂ}
    (h : ∀ a, SA k (fun t => x t a)) : SA k (fun t => Sp.pt (x t)) := by
  simpa only [affine_iff, Sp.toRingHom_pt]

lemma const_sp_iff {x : (Sp A).pt ℂ} :
    Const k x ↔ ∀ a, Const k (x.toRingHom a) := by
  refine ⟨toRingHom, fun h => affine_pt h ?_⟩
  intro ι d
  obtain ⟨s,hs⟩ := noeth (fun i => x.toRingHom (d i))
  exact ⟨s,fun _ => hs (.id _)⟩

@[sadef 1100] lemma sp_pt_const {σ : A →+* ℂ}
    (h : ∀ a, Const k (σ a)) : SA k (fun _ : T => Sp.pt σ) :=
  const <| const_sp_iff.mpr (by simpa only [Sp.toRingHom_pt])

lemma const_map (x : X.pt A) {σ : A →+* ℂ}
    (h : ∀ a, Const k (σ a)) : Const k (x.map σ) :=
  (pt x.hom).comp (sp_pt_const h)

end

section Algebraic

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma algebraic_map (σ : K →+* ℂ) (x : K) : Const k (σ x) :=
  complex_alg (IsAlgebraic.algHom (show K →ₐ[ℚ] ℂ from
    { σ with commutes' := fun q => by simp }) (Algebra.IsAlgebraic.isAlgebraic x))

lemma sp_const (x : (Sp K).pt ℂ) : Const k x :=
  const_sp_iff.mpr (algebraic_map _)

lemma pt_map (x : X.pt K) (σ : K →+* ℂ) : Const k (x.map σ) :=
  const_map _ (algebraic_map _)

end Algebraic

/-- The definable points are exactly the algebraic points. -/
lemma pt_const_iff [QE] (x : X.pt ℂ) :
    Const ∅ x ↔ ∃ y : X.pt qbar, y.map (algebraMap qbar ℂ) = x := by
  constructor
  · intro h
    have h' (a) : x.evalOs a ∈ qbar := by
      obtain ⟨r,hr,rfl⟩ := X.exists_regAt a
      exact mem_algebraicClosure_iff.mpr (const_complex_empty_iff.mp
        (h.eval_reg (r := r) (fun _ => hr)))
    refine ⟨(X.ptOs _).map (x.evalOs.codRestrict qbar h'), ?_⟩
    rw [Scheme.pt.map_map]
    exact x.ptOs_map_evalOs
  · rintro ⟨y,rfl⟩
    exact pt_map _ _

/-! ## Affine analytifications

Over a given base point, finitely many generators give coordinates
exhibiting a closed embedding, and semialgebraicity in both directions.
-/

namespace Affine

open Function

variable {ι : Type} (π : Sp A ⟶ Sp R) (s : (Sp R).pt ℂ) (g : ι → A)

/-- `g` generate A as an R-algebra. -/
def Generate : Prop := Surjective (MvPolynomial.eval₂Hom (Sp.pre π) g)

lemma generators [LocallyOfFiniteType π] :
    ∃ (n : ℕ) (g : Fin n → A), Generate π g := by
  let := (Sp.pre π).toAlgebra
  have h : Algebra.FiniteType R A :=
    RingHom.finiteType_algebraMap.mp (show (Sp.pre π).FiniteType from
      (show LocallyOfFiniteType (Sp.map (Sp.pre π)) ↔ _ from
        HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
          (by rw [Sp.map_pre]; infer_instance))
  obtain ⟨n,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  let g := fun i => q (MvPolynomial.X i)
  have : MvPolynomial.eval₂Hom (Sp.pre π) g = q.toRingHom := by
    ext <;> simp [g]
    rfl
  exact ⟨n,g,by rw [Generate, this]; exact hq⟩

noncomputable def coords (x : π.An s) : ι → ℂ := x.val.toRingHom ∘ g

@[sadef] lemma sa_coords : SA k (coords π s g) :=
  SA.pi fun _ => self.val.toRingHom _

lemma continuous_coords : Continuous (coords π s g) :=
  continuous_pi fun _ => Sp.continuous_toRingHom continuous_subtype_val _

lemma an_iff (x : (Sp A).pt ℂ) :
    π.pt x = s ↔ x.toRingHom.comp (Sp.pre π) = s.toRingHom := by
  rw [← Sp.ptEquiv.injective.eq_iff]
  conv_lhs => rw [← Sp.map_pre π, Sp.map_pt]
  exact eq_iff_iff.mp (congrArg (· = s.toRingHom) (Sp.toRingHom_pt _))

lemma eval_eq (x : π.An s) (p : MvPolynomial ι R) :
    x.val.toRingHom (MvPolynomial.eval₂Hom (Sp.pre π) g p) =
      MvPolynomial.eval₂ s.toRingHom (coords π s g x) p := by
  rw [← (an_iff ..).mp x.property]
  exact MvPolynomial.eval₂_comp_left ..

lemma continuous_eval₂ (p : MvPolynomial ι R) :
    Continuous (fun z => MvPolynomial.eval₂ s.toRingHom z p) := by
  simp only [← MvPolynomial.eval_map]
  exact MvPolynomial.continuous_eval _

lemma sa_eval₂ (p : MvPolynomial ι R) (hs : Const k s) :
    SA k (fun z => MvPolynomial.eval₂ s.toRingHom z p) :=
  mv_eval₂ p self (fun _ => const (hs.toRingHom _))

variable {π g} (hg : Generate π g)
include hg

lemma mem_range (z : ι → ℂ) :
    z ∈ Set.range (coords π s g) ↔
      ∀ p : RingHom.ker (MvPolynomial.eval₂Hom (Sp.pre π) g),
        MvPolynomial.eval₂ s.toRingHom z p.val = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ p
    rw [← eval_eq, RingHom.mem_ker.mp p.property, map_zero]
  · intro h
    let y := RingHom.liftOfSurjective _ hg
      ⟨MvPolynomial.eval₂Hom s.toRingHom z, fun p hp => h ⟨p,hp⟩⟩
    have e : y.comp (MvPolynomial.eval₂Hom (Sp.pre π) g) =
        MvPolynomial.eval₂Hom s.toRingHom z := RingHom.liftOfSurjective_comp ..
    have hy : π.pt (Sp.pt y) = s := by
      rw [an_iff, Sp.toRingHom_pt]
      exact RingHom.ext fun r => by simpa using DFunLike.congr_fun e (MvPolynomial.C r)
    refine ⟨⟨_,hy⟩, ?_⟩
    simp only [coords,Sp.toRingHom_pt]
    funext i
    simpa using DFunLike.congr_fun e (MvPolynomial.X i)

lemma closedEmbedding : IsClosedEmbedding (coords π s g) := by
  constructor
  · choose p hp using hg
    let e := fun z a => MvPolynomial.eval₂ s.toRingHom z (p a)
    refine IsEmbedding.of_comp (continuous_coords ..) (show Continuous e from
      continuous_pi fun _ => continuous_eval₂ ..) ?_
    have : e ∘ coords π s g = fun x => (x.val.toRingHom : A → ℂ) :=
      funext fun x => funext fun a => (eval_eq ..).symm.trans
        (congrArg _ (hp a))
    rw [this]
    exact (Sp.isEmbedding_toRingHom A).comp IsEmbedding.subtypeVal
  · have e := Set.ext (fun z => (mem_range s hg z).trans
      (mem_ofPred (a := z) (p := fun z =>
        ∀ p : RingHom.ker (MvPolynomial.eval₂Hom (Sp.pre π) g),
          MvPolynomial.eval₂ s.toRingHom z p.val = 0)).symm)
    rw [e, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_eval₂ ..) continuous_const


variable [Finite ι]

omit hg in
private lemma finite_test {J : Type} (d : J → MvPolynomial ι R) :
    ∃ F : Finset J, ∀ z,
      (∀ i ∈ F, MvPolynomial.eval₂ s.toRingHom z (d i) = 0) →
        ∀ i, MvPolynomial.eval₂ s.toRingHom z (d i) = 0 := by
  obtain ⟨F,h⟩ := noeth (fun i => MvPolynomial.map s.toRingHom (d i))
  exact ⟨F,fun z => by simpa only [MvPolynomial.eval_map] using h (MvPolynomial.eval z)⟩

lemma sa_range (hs : Const k s) : SA k (fun z => z ∈ Set.range (coords π s g)) := by
  let J := RingHom.ker (MvPolynomial.eval₂Hom (Sp.pre π) g)
  obtain ⟨F,h⟩ := finite_test s (fun i : J => i.val)
  have : SA k (fun z => ∀ i ∈ F, MvPolynomial.eval₂ s.toRingHom z i.val = 0) :=
    forall_mem_finset fun i _ => (sa_eval₂ s i.val hs).eq zero
  exact this.congr' fun z => (show _ ↔ ∀ i : J, MvPolynomial.eval₂ s.toRingHom z i.val = 0
    from ⟨h z,fun h i _ => h i⟩).trans (mem_range s hg z).symm

lemma reflects (hs : Const k s) {x : T → π.An s} (hx : SA k (fun t => coords π s g (x t))) :
    SA k x := by
  rw [subtype_iff]
  apply affine_pt
  · intro a
    obtain ⟨p,rfl⟩ := hg a
    exact ((sa_eval₂ s p hs).comp hx).congr fun _ => (eval_eq ..).symm
  · intro J d
    choose p hp using fun i => hg (d i)
    obtain ⟨F,h⟩ := finite_test s p
    exact ⟨F,fun t => by
      simpa only [← eval_eq, hp] using h (coords π s g (x t))⟩

lemma object (hs : Const k s) : SAObject k (π.An s) := by
  let e := Equiv.ofInjective _ (closedEmbedding s hg).injective
  refine SAObject.of_subtype _ (sa_range s hg hs) e
    (subtype_iff.mpr (sa_coords ..)) (reflects s hg hs ?_)
  exact self.val.congr fun z => congrArg Subtype.val (e.apply_symm_apply z).symm

end Affine

lemma affine_space (π : Sp A ⟶ Sp R) [LocallyOfFiniteType π] {s : (Sp R).pt ℂ}
    (hs : Const k s) : SASpace k (π.An s) := by
  obtain ⟨_,_,hg⟩ := Affine.generators π
  have := Affine.object s hg hs
  exact SASpace.of_embedding (Affine.sa_coords ..) (Affine.closedEmbedding s hg).isEmbedding

end SA
end OAI.NumberTheory.Transcendence.Geo

/-! ## Analytification of a finite-type scheme as a semialgebraic set

The affine charts give a finite open cover with coordinates. Compress each
coordinate block by a stereographic-type map that has limit 0 at infinity,
and extend it by zero outside the chart. Combining these gives an embedding
if separated, since compact subsets of charts are closed.
-/

noncomputable section

open CategoryTheory.Limits Filter

namespace OAI.NumberTheory.Transcendence.Geo

variable {k : Set ℝ}

section Topology

namespace Stamp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def compress (v : E) : ℝ × E :=
  let c := (max 1 ‖v‖)⁻¹ ^ 2
  (c,c • v)

lemma fst_ne (v : E) : (compress v).1 ≠ 0 := by
  dsimp only [compress]; positivity

private lemma decode (v : E) : (compress v).1⁻¹ • (compress v).2 = v :=
  inv_smul_smul₀ (fst_ne v) v

lemma continuous : Continuous (compress (E := E)) := by
  have h : Continuous (fun v : E => (max 1 ‖v‖)⁻¹ ^ 2) :=
    ((continuous_const.max continuous_norm).inv₀ (fun _ => by positivity)).pow 2
  exact h.prodMk (h.smul continuous_id)

lemma norm_compress (v : E) : ‖compress v‖ = (max 1 ‖v‖)⁻¹ := by
  let m := max 1 ‖v‖
  have : m ≠ 0 := by unfold m; positivity
  rw [show compress v = m⁻¹ ^ 2 • ((1:ℝ),v) from
    Prod.ext (mul_one _).symm rfl, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
    Prod.norm_def]
  simp only [norm_one]
  change m⁻¹ ^ 2 * m = m⁻¹
  rw [sq,mul_assoc,inv_mul_cancel₀ this,mul_one]


variable {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]

/-- Extend the compressed coordinates by zero off their chart. -/
structure On (i : U → X) (g : U → E) (f : X → ℝ × E) : Prop where
  isOpenEmbedding : IsOpenEmbedding i
  isClosedEmbedding : IsClosedEmbedding g
  apply (u : U) : f (i u) = compress (g u)
  outside (x : X) : x ∉ Set.range i → f x = 0

variable {i : U → X} {g : U → E} {f : X → ℝ × E}

lemma On.mem_range (h : On i g f) (x : X) : x ∈ Set.range i ↔ (f x).1 ≠ 0 := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [h.apply]; exact fst_ne _
  · exact fun hne => of_not_not fun hn => hne (by rw [h.outside x hn]; rfl)

lemma On.inj (h : On i g f) {x y} (hx : x ∈ Set.range i) (he : f x = f y) : x = y := by
  obtain ⟨v,rfl⟩ : y ∈ Set.range i := by rwa [h.mem_range, ← he, ← h.mem_range]
  obtain ⟨u,rfl⟩ := hx
  rw [h.apply,h.apply] at he
  apply congrArg i
  apply h.isClosedEmbedding.injective
  rw [← decode (g u), he, decode]


lemma On.nhds (h : On i g f) {x} (hx : x ∈ Set.range i) (l : Filter X)
    (hf : Tendsto f l (𝓝 (f x))) : l ≤ 𝓝 x := by
  have hne := (h.mem_range x).mp hx
  obtain ⟨u,rfl⟩ := hx
  have ht := (hf.fst_nhds.inv₀ hne).smul hf.snd_nhds
  rw [h.apply,decode] at ht
  intro s hs
  have hs' := h.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds hs
  rw [h.isClosedEmbedding.isEmbedding.nhds_eq_comap] at hs'
  obtain ⟨t,htt,hsub⟩ := hs'
  refine ((hf.fst_nhds.eventually (isOpen_ne.mem_nhds hne)).and (ht.eventually htt)).mono ?_
  rintro x ⟨hx,hxt⟩
  obtain ⟨v,rfl⟩ := (h.mem_range x).mpr hx
  exact hsub (show g v ∈ t from by simpa only [h.apply, decode] using! hxt)

lemma On.continuous [ProperSpace E] [T2Space X] (h : On i g f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Set.range i
  · obtain ⟨u,rfl⟩ := hx
    rw [ContinuousAt, ← h.isOpenEmbedding.map_nhds_eq, tendsto_map'_iff]
    change ContinuousAt (f ∘ i) u
    rw [show f ∘ i = compress ∘ g from funext h.apply]
    exact (Stamp.continuous.comp h.isClosedEmbedding.continuous).continuousAt
  · rw [ContinuousAt, h.outside x hx, Metric.tendsto_nhds]
    intro ε hε
    have hc := ((h.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 ε⁻¹)).image
      h.isOpenEmbedding.continuous).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds (fun hy => hx (image_subset_range _ _ hy))]
      with y hy
    rw [dist_zero_right]
    by_cases hm : y ∈ Set.range i
    · obtain ⟨u,rfl⟩ := hm
      rw [h.apply, norm_compress, inv_lt_comm₀ (by positivity) hε]
      exact lt_of_lt_of_le (show ε⁻¹ < ‖g u‖ from lt_of_not_ge fun hn =>
        hy (mem_image_of_mem _ (show g u ∈ Metric.closedBall 0 ε⁻¹ from
          Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))))
            (le_max_right ..)
    · rwa [h.outside y hm, norm_zero]

section Family

variable {ι : Type*} {U : ι → Type*} [∀ j, TopologicalSpace (U j)]
    {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    {i : ∀ j, U j → X} {g : ∀ j, U j → E j} {f : X → ∀ j, ℝ × E j}
    (h : ∀ j, On (i j) (g j) (fun x => f x j))
    (hc : ∀ x, ∃ j, x ∈ Set.range (i j))

include h hc in
lemma injective : Function.Injective f := by
  intro x y he
  obtain ⟨j,hx⟩ := hc x
  exact (h j).inj hx (congrFun he j)

include h hc in
lemma embedding [T2Space X] [∀ j, ProperSpace (E j)] : IsEmbedding f := by
  have hcont : Continuous f := continuous_pi fun j => (h j).continuous
  refine ⟨isInducing_iff_nhds.mpr fun x => le_antisymm
    (map_le_iff_le_comap.mp hcont.continuousAt) ?_, injective h hc⟩
  obtain ⟨j,hx⟩ := hc x
  exact (h j).nhds hx _ (tendsto_pi_nhds.mp tendsto_comap j)

end Family

end Stamp

end Topology


/-- Compactification block-map, semialgebraic. -/
@[sadef] lemma SA.compress {ι : Type*} [Fintype ι] :
    SA k (Stamp.compress (E := ι → ℂ)) := by
  unfold Stamp.compress
  sadef

/-- A criterion to be semialgebraic via a family of charts. -/
lemma SAObject.of_cover {X Y : Type*} [SACoord X] [SACoord Y] [SAObject k Y]
    {f : X → Y} (hf : SA k f) (hinj : Function.Injective f)
    {ι : Type*} [Finite ι] {U : ι → Type*} [∀ j, SACoord (U j)] [∀ j, SAObject k (U j)]
    {i : ∀ j, U j → X} (hi : ∀ j, SA k (i j)) (hc : ∀ x, ∃ j, x ∈ Set.range (i j)) :
    SAObject k X := by
  have hr : SA k (fun y => y ∈ Set.range f) := by
    have : SA k (fun y => ∃ j u, f (i j u) = y) := by sadef
    refine this.congr' fun y => ⟨?_,?_⟩
    · rintro ⟨_,_,h⟩; exact ⟨_,h⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨j,u,rfl⟩ := hc x
      exact ⟨j,u,rfl⟩
  let e := Equiv.ofInjective _ hinj
  refine of_subtype _ hr e (SA.subtype_iff.mpr hf) (SA.by_coord.mpr fun c hc' => ?_)
  have := SA.of_coord (k := k) hc'
  refine SA.of_iff (fun y t => ∃ j u, f (i j u) = y.val ∧ c (i j u) = t)
    (by sadef) (fun y t => ?_)

  have he : f (e.symm y) = y.val := congrArg Subtype.val (e.apply_symm_apply y)
  constructor
  · rintro rfl
    obtain ⟨j,u,hu⟩ := hc (e.symm y)
    exact ⟨j,u,(congrArg f hu).trans he,congrArg c hu⟩
  · rintro ⟨j,u,h,rfl⟩
    exact congrArg c (hinj (he.trans h.symm))

namespace SA

variable {R A : Type} [CommRing R] [CommRing A]
variable {X Y S : Scheme.{0}}

namespace Affine

variable (i : Sp A ⟶ X) [IsOpenImmersion i] {n : ℕ} (g : Fin n → A)

open Classical in
def stamp (x : X.pt ℂ) : ℝ × (Fin n → ℂ) :=
  if h : x.support ∈ Set.range i then
    Stamp.compress ((x.lift i h).toRingHom ∘ g)
  else 0

@[sadef] lemma sa_stamp : SA k (stamp i g) := by
  have : SA k (fun x : X.pt ℂ => x.support ∈ Set.range i) :=
    self.support i.opensRange
  unfold stamp
  sadef

lemma stamp_apply (x : (Sp A).pt ℂ) :
    stamp i g (i.pt x) = Stamp.compress (x.toRingHom ∘ g) := by
  have hm : (i.pt x).support ∈ Set.range i := ⟨x.support,rfl⟩
  have e : (i.pt x).lift i hm = x :=
    i.pt_injective (Scheme.pt.pt_lift ..)
  rw [stamp, dite_eq_left hm, e]

lemma mem_range_an_iff {π : X ⟶ S} {q : Sp A ⟶ S} {s : S.pt ℂ}
    (w : i ≫ π = q) (x : π.An s) :
    x ∈ Set.range (i.an w) ↔ x.val.support ∈ Set.range i := by
  rw [i.range_an_support]
  rfl

lemma stamp_on {π : X ⟶ Sp R} {q : Sp A ⟶ Sp R}
    (w : i ≫ π = q) (hg : Generate q g) (s : (Sp R).pt ℂ) :
    Stamp.On (i.an w) (coords q s g) (fun x => stamp i g x.val) where
  isOpenEmbedding := i.isOpenEmbedding_an w
  isClosedEmbedding := closedEmbedding s hg
  apply x := stamp_apply i g x.val
  outside x hx := by
    rw [mem_range_an_iff] at hx
    rw [stamp,dite_eq_right hx]

end Affine


section Sp

variable (π : X ⟶ Sp R) [LocallyOfFiniteType π] {s : (Sp R).pt ℂ}
    (hs : Const k s)
include hs

private lemma charts_aux {ι : Type} [Finite ι] {B : ι → Type} [∀ j, CommRing (B j)]
    (i : ∀ j, Sp (B j) ⟶ X) [inst : ∀ j, IsOpenImmersion (i j)]
    (hc : ∀ x : X, ∃ j, x ∈ Set.range (i j)) :
    SAObject k (π.An s) ∧ (T2Space (π.An s) → SASpace k (π.An s)) := by
  choose n g hg using fun j => Affine.generators (i j ≫ π)
  let u := fun j => ((i j).an rfl : (i j ≫ π).An s → π.An s)
  have cover x : ∃ j, x ∈ Set.range (u j) :=
    (hc x.val.support).imp fun j => (Affine.mem_range_an_iff ..).mpr
  let f := fun x : π.An s => fun j => Affine.stamp (i j) (g j) x.val
  have hf : SA k f := by unfold f; sadef
  have hone j : Stamp.On (u j) _ (fun x => f x j) :=
    Affine.stamp_on _ _ rfl (hg j) s
  have (j : ι) : SAObject k ((i j ≫ π).An s) := Affine.object s (hg j) hs
  have obj := SAObject.of_cover hf (Stamp.injective (f := f) hone cover) (fun _ => an ..) cover
  exact ⟨obj,fun _ => SASpace.of_embedding hf (Stamp.embedding hone cover)⟩


private lemma charts [QuasiCompact π] :
    SAObject k (π.An s) ∧ (T2Space (π.An s) → SASpace k (π.An s)) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  let c := X.affineCover.finiteSubcover
  exact charts_aux π hs (inst := show ∀ j, IsOpenImmersion (c.f j) by infer_instance) c.f fun x => ⟨_,c.covers x⟩

end Sp

section

variable (π : X ⟶ S) [LocallyOfFiniteType π] [QuasiCompact π] {s : S.pt ℂ}

private lemma result (hs : Const k s) :
    SAObject k (π.An s) ∧ (T2Space (π.An s) → SASpace k (π.An s)) := by
  obtain ⟨B,_,i,_,t,hit⟩ := s.exists_affine
  let e := (IsPullback.of_hasPullback π i).anHomeomorph hit
  have he : SA k e := anSq _ i pullback.condition hit
  have he' : SA k e.symm := by
    rw [subtype_iff]
    apply pt_reflects (pullback.fst π i)
    exact self.val.congr fun x => congrArg Subtype.val (e.apply_symm_apply x).symm
  have ht : Const k t := pt_reflects i (by simpa only [hit] using hs)
  obtain ⟨_,h⟩ := charts (pullback.snd π i) ht
  refine ⟨SAObject.of_equiv e.symm.toEquiv he' he, fun _ => ?_⟩
  have := h e.isEmbedding.t2Space
  exact SASpace.of_homeomorph e.symm he' he

lemma an_object (hs : Const k s) : SAObject k (π.An s) :=
  (result π hs).1

/-- A separated finite type scheme fibers into semialgebraic spaces. -/
lemma an_space [IsSeparated π] (hs : Const k s) : SASpace k (π.An s) :=
  (result π hs).2 inferInstance

end

instance (π : X ⟶ S) [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π] (s : S.pt ℂ) :
    SASpace univ (π.An s) :=
  an_space π const_univ

instance {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (π : X ⟶ Sp K) [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π] (s : (Sp K).pt ℂ) :
    SASpace k (π.An s) :=
  an_space π (sp_const s)

end SA
end OAI.NumberTheory.Transcendence.Geo
