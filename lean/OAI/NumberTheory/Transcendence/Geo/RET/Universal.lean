module

public import OAI.NumberTheory.Transcendence.Geo.RET.Propagation
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import OAI.NumberTheory.Transcendence.Curves.Cover.RET
import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import OAI.NumberTheory.Transcendence.Geo.An.SolAff

/-!
# Trivializing all n-sheeted covers of the punctured line

First make a pointed finite connected covering that maps to any n-sheeted
cover at any choice of point over the basepoint, at one embedding. Use finite
generation and topological realization by path actions.

Over an algebraically closed field this can be algebraized by the punctured
line Riemann existence theorem. Further, maps to another cover algebraize,
so exist also at the other embeddings; by connectedness, distinct such maps
give distinct lifts even when evaluated at a point. Hence the result is
universal at every embedding, over any basepoint.
-/

noncomputable section

open Set Function

namespace OAI.NumberTheory.Transcendence.Analytic.Universal

open OAI.NumberTheory.Transcendence.Curves

section

variable {X : Type} [TopologicalSpace X] [StronglyLocallyContractibleSpace X]
  [PathConnectedSpace X] [T2Space X]

/-- A connected finite pointed cover dominating all pointed n-sheeted ones.
Use the regular action on the product indexed by permutation representations,
then cut to a connected component. -/
private theorem universal_covering (n : ℕ) (x : X)
    [Finite (FundamentalGroup X x →* Equiv.Perm (Fin n))] :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → X) (a : E),
      FinCovering p ∧ ConnectedSpace E ∧ p a = x ∧
        ∀ {D : Type} [TopologicalSpace D] {q : D → X},
          FinCovering q → Nat.card (Pfiber q x) = n →
          ∀ b : Pfiber q x, ∃ f : E → D, Continuous f ∧ (∀ z, q (f z) = p z) ∧ f a = b := by
  let I := FundamentalGroup X x →* Equiv.Perm (Fin n)
  let G := I → Equiv.Perm (Fin n)
  let ρ : FundamentalGroup X x →* G := MonoidHom.pi id
  obtain ⟨E, t, p, hp, ⟨e⟩⟩ :=
    (PathAction.ofLoops ((MulAction.toPermHom G G).comp ρ)).exists_finCovering
  let a := e.e x 1
  have := Covering.locallyPath hp.covering
  have := Covering.t2Space hp.covering
  refine ⟨connectedComponent a.val, inferInstance, p ∘ Subtype.val,
    ⟨_, mem_connectedComponent⟩,
    hp.comp (.subtype isClopen_connectedComponent),
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent, a.property, ?_⟩
  intro D _ q hq hn b
  have := hq.finite x
  let w := Finite.equivFinOfCardEq hn
  let i : I := w.permCongrHom.toMonoidHom.comp ((Covering.action hq.covering).loops x)
  let k (z : Pfiber p x) := w.symm ((e.e x).symm z i (w b))
  have ka : k a = b := by
    unfold k a
    rw [Equiv.symm_apply_apply]
    exact w.symm_apply_apply b
  have ki (γ : πpath x x) (z : Pfiber p x) :
      hq.covering.monodromy γ (k z) = k (hp.covering.monodromy γ z) := by
    have ez : (e.e x).symm (hp.covering.monodromy γ z) = ρ γ * (e.e x).symm z := by
      have := e.symm.commutes γ z
      rw [PathAction.ofLoops_loop] at this
      exact this.symm
    unfold k
    rw [ez]
    refine w.injective ?_
    rw [w.apply_symm_apply]
    rfl
  obtain ⟨f, fc, fq, fa⟩ := Covering.exists_continuous_loops hp.covering hq.covering k ki
  exact ⟨_, fc.comp continuous_subtype_val, fun _ => fq _, (fa a).trans (congrArg _ ka)⟩

end

variable {F : Type} [Field F]

section

private def ManyMaps {L : Line F} (A : Cover L) (n : ℕ) : Prop :=
  ∀ B : Cover L, B.deg = n → Nonempty (Fin n ↪ (B →ₐ[L.R] A))

private lemma exists_manyMaps [FreeLine] [Cover.RET] [IsAlgClosed F]
    (ι : F →+* ℂ) (L : Line F) (n : ℕ) :
    ∃ A : Cover L, ConnectedSpace (A.Pt ι) ∧ ManyMaps A n := by
  let S := L.poles ι
  let x := toU S 0
  obtain ⟨r⟩ := FreeLine.basis_U S
  have : Finite (FundamentalGroup (U S) x →* Equiv.Perm (Fin n)) :=
    Finite.of_injective (fun σ i => σ (r.gen x i)) (fun _ _ h => r.hom_ext (congrFun h))
  have := CManifold.slc ℂ
  have := (isOpen_U S).stronglyLocallyContractibleSpace
  obtain ⟨E, t, p, a, hp, hc, -, h⟩ := universal_covering n x
  obtain ⟨A, e, eq⟩ := Cover.RET.ess_surj L ι p hp.covering hp.finite_fiber
  refine ⟨A, e.surjective.connectedSpace e.continuous, ?_⟩
  intro B hn
  have hB : FinCovering (B.proj ι) := ⟨B.isCoveringMap ι, B.finite_fiber_proj ι⟩
  have hn' := (B.card_fiber_proj ι x).trans hn
  have lifts (b : Pfiber (B.proj ι) x) :
      ∃ u : B →ₐ[L.R] A, Cover.pull u (e a) = b := by
    obtain ⟨f, fc, fq, fa⟩ := h hB hn' b
    obtain ⟨u, hu⟩ := (Cover.RET.full _ (fc.comp e.symm.continuous) (fun z => by
      have : B.proj ι (f (e.symm z)) = A.proj ι z := by
        rw [fq, ← eq, e.apply_symm_apply]
      exact congrArg Subtype.val this)).exists
    exact ⟨u, by rw [hu, comp_apply, e.symm_apply_apply, fa]⟩
  choose u hu using lifts
  have := hB.finite x
  refine ⟨(Finite.equivFinOfCardEq hn').symm.toEmbedding.trans ⟨u, fun b b' w => ?_⟩⟩
  exact Subtype.ext (by rw [← hu, ← hu, w])

variable {L : Line F} {A : Cover L} {ι : F →+* ℂ} {n : ℕ}

private lemma lift_manyMaps (h : ManyMaps A n) [PreconnectedSpace (A.Pt ι)]
    (B : Cover L) (hn : B.deg = n) : LiftThrough (B.proj ι) (A.proj ι) := by
  intro a b hb
  obtain ⟨u⟩ := h B hn
  let f (i : Fin n) : Pfiber (B.proj ι) (A.proj ι a) := ⟨_, Cover.proj_pull (u i) a⟩
  have fi : Injective f := by
    intro i j hij
    refine u.injective (Cover.pull_injective ι ?_)
    exact (B.isCoveringMap ι).eq_of_comp_eq
      (Cover.continuous_pull ..) (Cover.continuous_pull ..)
      (funext fun z => by simp) a (congrArg Subtype.val hij)
  have := (B.finite_fiber_proj ι (A.proj ι a)).to_subtype
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective_of_equiv
    (Finite.equivFinOfCardEq ((B.card_fiber_proj ι _).trans hn)).symm).mp fi ⟨b, hb⟩
  exact ⟨_, Cover.continuous_pull (u i) _, Cover.proj_pull _, congrArg Subtype.val hi⟩

/-- A map through which all n-sheeted covers can be lifted. -/
@[expose] public def Trivializes {Y V : Type} [TopologicalSpace Y] [TopologicalSpace V]
    (n : ℕ) (p : Y → V) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {M : Type} [TopologicalSpace M]
    {f : M → X}, FinCovering f → (∀ x, Nat.card (Pfiber f x) = n) →
    ∀ {g : V → X}, Continuous g → LiftThrough f (g ∘ p)

private lemma trivializes_manyMaps [Cover.RET] [IsAlgClosed F]
    (h : ManyMaps A n) [PreconnectedSpace (A.Pt ι)] :
    Trivializes n (A.proj ι) := by
  intro X _ _ M _ f hf hn g hg a m hm
  let V := U (L.poles ι)
  let Z := {w : V × M | g w.1 = f w.2}
  let v := A.proj ι a
  let z : Z := ⟨(v, m), hm.symm⟩
  have hZ := hf.pullback hg
  obtain ⟨B, e, he⟩ := Cover.RET.ess_surj L ι _ hZ.covering hZ.finite_fiber
  have he' (b : B.Pt ι) : (e.symm b).val.1 = B.proj ι b := by
    rw [← he, e.apply_symm_apply]
  have eq (b : B.Pt ι) : f (e.symm b).val.2 = g (B.proj ι b) :=
    (show g _ = _ from (e.symm b).property).symm.trans (congrArg g (he' b))
  have hB : B.deg = n := by
    rw [← B.card_fiber_proj ι v, ← hn (g v)]
    symm
    apply Nat.card_congr
    exact {
      toFun := fun t => ⟨_, he ⟨(v, t), Eq.symm t.property⟩⟩
      invFun := fun b => ⟨_, (eq b).trans (congrArg g b.property)⟩
      left_inv := fun t => Subtype.ext (by simp)
      right_inv := fun b => Subtype.ext (e.symm.injective (by
        rw [e.symm_apply_apply]
        exact Subtype.ext (Prod.ext ((he' b).trans b.property).symm rfl))) }
  obtain ⟨l, lc, lw, la⟩ := lift_manyMaps h B hB a (e z) (he z)
  exact ⟨_, (e.symm.continuous.comp lc).subtype_val.snd,
    fun c => (eq (l c)).trans (congrArg g (lw c)),
    by simp [la, z]⟩

end

open AlgebraicGeometry SFT CategoryTheory

open PrimeSpectrum in
private lemma principal_open {R : Type} [CommRing R] [IsPrincipalIdealRing R]
    (V : Set (PrimeSpectrum R)) (ho : IsOpen V) (hne : V.Nonempty) :
    ∃ d : R, d ≠ 0 ∧ (basicOpen d : Set _) = V := by
  obtain ⟨s, hs⟩ := (isClosed_iff_zeroLocus _).mp ho.isClosed_compl
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal (Ideal.span s)
  change Ideal.span s = Ideal.span {d} at hd
  rw [← zeroLocus_span, hd, zeroLocus_span] at hs
  have e : (basicOpen d : Set _) = V := by
    rw [basicOpen_eq_zeroLocus_compl, ← hs, compl_compl]
  refine ⟨d, fun h => ?_, e⟩
  rw [← e, h, basicOpen_zero] at hne
  exact not_nonempty_empty hne

private lemma line_iso {V : SchFT F} [Nonempty V.X] (i : V ⟶ Params Unit F)
    [IsOpenImmersion i.hom] :
    ∃ L : Line F, Nonempty (aff F L.R ≅ V) := by
  let e : Params Unit F ≅ aff F (Polynomial F) :=
    affIso (MvPolynomial.uniqueAlgEquiv F Unit).symm
  let j := i ≫ e.hom
  have : IsOpenImmersion j.hom := by
    change IsOpenImmersion (i.hom ≫ e.hom.hom)
    infer_instance
  obtain ⟨d, hd, hr⟩ := principal_open (R := Polynomial F) (range j.hom)
    j.hom.opensRange.isOpen (range_nonempty _)
  obtain ⟨L, hr⟩ : ∃ L : Line F,
      (PrimeSpectrum.basicOpen L.d : Set (PrimeSpectrum (Polynomial F))) = range j.hom :=
    ⟨⟨d, hd⟩, hr⟩
  let l := affMap (IsScalarTower.toAlgHom F (Polynomial F) L.R)
  have : IsOpenImmersion l.hom := IsOpenImmersion.of_isLocalization (S := L.R) L.d
  have eq : range l.hom = range j.hom :=
    (PrimeSpectrum.localization_away_comap_range L.R L.d).trans hr
  refine ⟨L, ⟨SFT.isoMk (IsOpenImmersion.isoOfRangeEq _ _ eq) ?_⟩⟩
  rw [← j.over, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, l.over]

/-- A nonempty finite étale connected cover of our punctured line
which, at every embedding, kills all n-sheeted topological coverings. -/
public theorem universal [Connectivity] [FreeLine] [Cover.RET] [IsAlgClosed F]
    (ι : F →+* ℂ) (n : ℕ) {V : SchFT F} [Nonempty V.X]
    (i : V ⟶ Params Unit F) [IsOpenImmersion i.hom] :
    ∃ (C : SchFT F) (p : C ⟶ V),
      ConnectedSpace C.X ∧ IsFinite p.hom ∧ Etale p.hom ∧
      ∀ s : (Sp F).pt ℂ, Trivializes n (p.pt (s := s)) := by
  obtain ⟨L, ⟨e⟩⟩ := line_iso i
  obtain ⟨A, hc, h⟩ := exists_manyMaps ι L n
  let m := IsScalarTower.toAlgHom F L.R A
  let C := aff F A
  let q := affMap m
  have : ConnectedSpace C.X :=
    (Connectivity.conn_iff _ _).mp <|
      (Sol.affPtHomeo ι A).surjective.connectedSpace (Sol.affPtHomeo ι A).continuous
  refine ⟨C, q ≫ e.hom, this, ?_, ?_, ?_⟩
  · have : IsFinite (Sp.map (algebraMap L.R A)) :=
      (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
    change IsFinite (Sp.map (algebraMap L.R A) ≫ e.hom.hom)
    infer_instance
  · have : Etale (Sp.map (algebraMap L.R A)) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
    change Etale (Sp.map (algebraMap L.R A) ≫ e.hom.hom)
    infer_instance
  intro s
  obtain ⟨σ, rfl⟩ : ∃ σ, Sp.pt σ = s := ⟨_, Sp.pt_toRingHom _⟩
  let a : C.pt (Sp.pt σ) ≃ₜ A.Pt σ := (Sol.affPtHomeo σ A).symm
  have : ConnectedSpace (C.pt (Sp.pt σ)) := (Connectivity.conn_iff _ _).mpr this
  have := a.surjective.connectedSpace a.continuous
  let b : U (L.poles σ) → V.pt (Sp.pt σ) :=
    e.hom.pt ∘ Sol.affPt ∘ (L.solEquiv σ).symm
  have bc : Continuous b := (e.hom.continuous_pt _).comp
    (Sol.continuous_affPt.comp (L.solEquiv σ).symm.continuous)
  have eq (c : C.pt (Sp.pt σ)) : (q ≫ e.hom).pt c = b (A.proj σ (a c)) := by
    rw [pt_comp]
    change _ = e.hom.pt ((L.solEquiv σ).symm
      (L.solEquiv σ ((a c).comp m))).affPt
    rw [Homeomorph.symm_apply_apply, Sol.affPt_comp]
    exact (congrArg (e.hom.pt ∘ q.pt) (a.symm_apply_apply c)).symm
  intro X _ _ M _ f hf hn g hg
  rw [show g ∘ _ = (((g ∘ b) ∘ A.proj σ) ∘ a) from funext fun c => congrArg _ (eq c)]
  exact (trivializes_manyMaps h hf hn (hg.comp bc)).comp a.continuous

end OAI.NumberTheory.Transcendence.Analytic.Universal
