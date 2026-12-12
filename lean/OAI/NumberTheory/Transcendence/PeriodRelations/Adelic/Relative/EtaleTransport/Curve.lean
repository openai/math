module

import Mathlib.Data.Finsupp.Encodable

public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.Fibers
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Primitive
public import OAI.NumberTheory.Transcendence.Lefschetz.HSOps
public import OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.Affine
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-!
# Fiber computation over an affine curve

For a solid cell concentrated in one term over a smooth affine base over a
countable field,
the topological fiber computation hypothesis of Reflect is satisfied.
Moreover, in dimension ≤1 the countability hypothesis is satisfied.
Thus étale fiber computation holds in this case.

This step uses all the preceding arguments — the support cutoff,
diagram chase, and singular/sheaf germ test.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport

open AlgebraicGeometry CategoryTheory
open Arch Betti Topology Function Filter Cell

variable {A : Type} [CommRing A] (X : SchFT A)

open Analytic Set in
lemma discs {M : Type} [TopologicalSpace M] [Plots M]
    (x : M) {d : ℕ} (h : HasDim x d) {U : Set M} (hu : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsCompact V ∧ ∀ v : V, Collapses v := by
  obtain ⟨e,hx⟩ := h
  let c := e.toOpenPartialHomeomorph
  have hx' := c.map_source hx
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.open_target.mem_nhds hx')
      (c.symm.continuousAt hx' (by rwa [c.left_inv hx] : U ∈ 𝓝 (c.symm (c x)))))
  let B := Metric.closedBall (c x) r
  have ht : B ⊆ c.symm.source := hsub.trans inter_subset_left
  refine ⟨c.symm '' B,?_, image_subset_iff.mpr (hsub.trans inter_subset_right),
    (isCompact_closedBall _ _).image_of_continuousOn
      (c.symm.continuousOn.mono ht),
    fun _ => .of_homeo (c.symm.homeomorphOfImageSubsetSource ht rfl).symm
      (.convex (convex_closedBall ..) _)⟩
  filter_upwards [c.open_source.mem_nhds hx,
    c.continuousAt hx (Metric.closedBall_mem_nhds (c x) hr)]
    with y hy hy' using ⟨_,hy',c.left_inv hy⟩

lemma probe_qiso (solid : Solid (single X))
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    (p : C(T, (Sp A).pt ℂ)) (t : T) (h : Collapses t) (m : ℕ) :
    (Betti.pull (ZMod m) ((SpaceOver.ev p t rfl).app
      ((SFT.anOver _).obj X)).hom).Qiso := by
  intro i
  let τ := (SFT.anOver _).whiskerLeft (SpaceOver.ev p t rfl)
  have e := singleS_natS (A := X) (i := i) _ (ZMod m) τ
  apply (Bijective.of_comp_iff _ (singleS (SFT.anProbe p) (ZMod m) i X).bijective).mp
  exact (congrArg Bijective (funext e)).mp
    ((singleS _ (ZMod m) i X).bijective.comp (solid.bijective (ZMod m) i p t h rfl))

section Top

variable {S : Scheme.{0}} (p : Sp A ⟶ S) (s : S.pt ℂ)

abbrev f.an := relMap X.π (π' := p) rfl s

def fiberHomeo (y : p.An s) :
    (f.an X p s ⁻¹' {y}) ≃ₜ X.pt y.val where
  toFun z := ⟨z.val.val,congrArg Subtype.val (show f.an X p s z.val = y from z.property)⟩
  invFun z := ⟨⟨z.val,by rw [Scheme.pt.pt_comp,z.property,y.property]⟩,
    show f.an X p s _ = y from Subtype.ext z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma preimage_qiso (solid : Solid (single X))
    (V : Set (p.An s)) [T2Space V] [CompactSpace V] (y : p.An s)
    (hy : y ∈ V) (hc : Collapses (⟨y,hy⟩ : V)) (m : ℕ) :
    (betStep m (Set.preimage_mono (f := f.an X p s)
      (Set.singleton_subset_iff.mpr hy))).Qiso := by
  let q : C(V, (Sp A).pt ℂ) :=
    ⟨_,continuous_subtype_val.comp continuous_subtype_val⟩
  let b : (f.an X p s ⁻¹' V) ≃ₜ ((SFT.anProbe q).obj X) :=
    ((TopCart.subtype (f.an X p s).continuous V).paste_horiz
      (inc_cart X.π (π' := p) rfl s)).homeo
  let a := fiberHomeo X p s y
  let u := ((SpaceOver.ev q ⟨y,hy⟩ rfl).app ((SFT.anOver _).obj X)).hom
  let i := incl (Set.preimage_mono (f := f.an X p s) (Set.singleton_subset_iff.mpr hy))
  have e : ContinuousMap.comp ⟨_,b.continuous⟩ i = u.comp ⟨_,a.continuous⟩ := by
    ext z
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    exact z.property
  refine (Betti.pull_qiso_of_homeo ⟨_,b.continuous⟩ b.isHomeomorph (A := ZMod m)).cancel_right ?_
  unfold betStep
  erw [← Betti.pull_comp,e, Betti.pull_comp]
  exact (Betti.pull_qiso_of_homeo ⟨_,a.continuous⟩ a.isHomeomorph).comp (probe_qiso X solid q _ hc m)

lemma around [TopSite.LocalSlice.{0,0}] [AnRegular] [IsSFT p] [Smooth p]
    (solid : Solid (single X)) (y : p.An s) (m : ℕ) :
    Around m (f.an X p s) y := by
  apply Test.around
  refine test_of_betti ((SFT.mk _ (X.π ≫ p)).bettiRegular s)
    ((X.bettiRegular y.val).homeomorph (fiberHomeo X p s y).symm) ?_
  intro U hu
  obtain ⟨V,hV,sub,compact,col⟩ := discs y (p.hasDim_an y) hu
  have := isCompact_iff_compactSpace.mp compact
  exact ⟨V,hV,sub,_, preimage_qiso X p s solid V y (mem_of_mem_nhds hV) (col _) m⟩

end Top

variable (K : Type) [Field K] [Countable K]
variable [IsDomain A] [Algebra K A] [Algebra.Smooth K A]
  [Ring.DimensionLEOne A]

lemma countable_bad (s : (Sp K).pt ℂ) :
    {y : (Sp.map (algebraMap K A)).An s | ¬ HasLift y.val}.Countable := by
  let := s.toRingHom.toAlgebra
  -- as in Two/Jets/Global/Regular
  obtain ⟨ι,_,_,surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType K A)
  have : Countable (MvPolynomial ι K) := AddMonoidAlgebra.coeffEquiv.injective.countable
  have := surj.countable
  have := Algebra.FiniteType.isNoetherianRing K A
  have : Countable (Ideal A) :=
    (show Function.Surjective (fun s : Finset A => Ideal.span (s : Set A)) from
      fun I => IsNoetherian.noetherian I).countable
  let M := {I : Ideal A // I.IsMaximal}
  have (i : M) : Finite ((A ⧸ i.val) →ₐ[K] ℂ) := by
    have := i.property
    let := Ideal.Quotient.field i.val
    have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ i.val)
    infer_instance
  let mk (x : Σ i : M, (A ⧸ i.val) →ₐ[K] ℂ) : (Sp A).pt ℂ :=
    Sp.pt (x.2.toRingHom.comp (Ideal.Quotient.mk _))
  refine ((Set.countable_range mk).preimage Subtype.val_injective).mono fun z hz => ?_
  let y := z.val
  have hy : ¬ HasLift y := hz
  have eq : y.toRingHom.comp (algebraMap K A) = s.toRingHom := by
    rw [← z.property]; simp [y]
  have hn : RingHom.ker y.toRingHom ≠ ⊥ := by
    intro h
    refine hy (hasLift_generic _ ((PrimeSpectrum.ext ?_).trans
      (genericPoint_eq_bot_of_affine _).symm))
    rw [Sp.support_asIdeal_field]
    exact h
  let i : M := ⟨_,Ring.DimensionLEOne.maximalOfPrime hn (RingHom.ker_isPrime _)⟩
  let g := Ideal.Quotient.lift i.val y.toRingHom (fun _ h => h)
  exact ⟨⟨i,⟨g,fun q =>
      (by rw [IsScalarTower.algebraMap_apply K A (A ⧸ i.val)]; exact DFunLike.congr_fun eq q)⟩⟩,
    show Sp.pt y.toRingHom = y by simp⟩

variable [EtaleAnFacts] [ArtinComparison] [ArtinProper.{1}] [EtLocalBC.{0}]
  [TopSite.LocalSlice.{0,0}] [AnRegular]

include K

theorem curve (solid : Solid (single X))
    (m : ℕ) [NeZero m]
    {L : Type} [Field L] [IsAlgClosed L] {x : Sp L ⟶ Sp A}
    {Z : Scheme} {j : Z ⟶ X.X} {g : Z ⟶ Sp L}
    (sq : IsPullback j g X.π x)
    (t : (Sp L).pt ℂ) :
    Sound m (EtSite.cart sq) (toGeomPt t) := by
  let p := Sp.map (algebraMap K A)
  have : Smooth p := HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  have : IsSFT p := {}
  let B := SFT.mk _ p
  have : IsAffine B.X := inferInstanceAs (IsAffine (Sp A))
  have := SFT.Compactifiable.of_affine B
  obtain ⟨M⟩ := B.nonempty_cModel
  let s := p.pt (x.pt t)
  exact stalk_of_compactification (p := p) rfl
    ⟨_,M.P.π,M.j.hom,inferInstance,inferInstance,M.j.over⟩
    (s := s) (countable_bad K s)
    (fun y => around X p s solid y m) ⟨x.pt t,rfl⟩ t rfl sq

/-- In particular base change to every complex fibre. -/
theorem curve_bc (solid : Solid (single X))
    (m : ℕ) [NeZero m]
    {x : Sp ℂ ⟶ Sp A}
    {Z : Scheme} {j : Z ⟶ X.X} {g : Z ⟶ Sp ℂ}
    (sq : IsPullback j g X.π x) :
    Geom.BaseChange (EtSite.cart sq) (Coeff m (EtSite X.X)) := by
  let u := (bc m (EtSite.cart sq)).hom
  have h (p) := Cx.Hom.qiso_iff_across (u.arrow.globalEval p)
    ((CxSh.globalEval_qiso _ (isStrictCenter_field _).etCenter))
    (CxSh.globalEval_qiso _ (isStrictCenter_field _).etCenter)
  exact (sound_iff m _).mp (fun p => (h p).mp ((h _).mpr (curve X K solid m sq complexBase)))

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport
