module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.NegativeTwists
public import OAI.NumberTheory.Vojta.Geometry.JetCounting.UniformConcentration
public import OAI.NumberTheory.Vojta.Geometry.WittTransition.ImplicitCriterion
public import OAI.NumberTheory.ABC.Zero.Statement
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Projection
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.SpreadingOut
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.FiberBounds

/-! # Negative twist certificate with index exception
-/

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial TwistCertificate


/-- Finite-type maps to the ultraproduct are internal on any
specified finite list. -/
private lemma internal {ι T J : Type} [CommRing T] (hT : Algebra.FiniteType ℤ T)
    {u : Ultrafilter ι} {R : ι → Type} [∀ i, CommRing (R i)]
    (φ : T →+* Ultrafield u R) [Finite J] (x : J → T)
    (y : J → ∀ i, R i) (hy : ∀ j, Ultrafield.mk (y j) = φ (x j)) :
    ∀ᶠ i in u, ∃ r : T →+* R i, ∀ j, r (x j) = y j i := by
  obtain ⟨s, f, h⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial).mp
    hT
  let q := f.toRingHom
  let g := eval₂Hom (algebraMap ℤ _) (fun j => (φ (q (X j))).rep)
  have eq : Ultrafield.mk.comp g = φ.comp q := by
    refine ringHom_ext' (Subsingleton.elim ..) (fun j => ?_)
    simp [g]
  obtain ⟨k, hk⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance (RingHom.ker q)
  choose p hp using fun j => h (x j)

  have hzero : ∀ᶠ i in u, ∀ a ∈ k, g a i = 0 := by
    refine (eventually_all_finset _).mpr fun a ha =>
      Ultrafield.mk_eq_zero.mp ((DFunLike.congr_fun eq a).trans ?_)
    have : q a = 0 := hk.le (Ideal.subset_span ha)
    rw [RingHom.comp_apply, this, map_zero]
  have hlabel : ∀ᶠ i in u, ∀ j, g (p j) i = y j i := by
    refine eventually_all.mpr fun j =>
      Ultrafield.mk_eq_mk.mp ((DFunLike.congr_fun eq _).trans ?_)
    rw [hy, ← hp]
    rfl
  filter_upwards [hzero, hlabel] with i hi he
  let r := (Pi.evalRingHom R i).comp g
  have hk' : RingHom.ker q ≤ RingHom.ker r := by
    rw [← hk, Ideal.span_le]
    exact fun a ha => hi a ha
  refine ⟨q.liftOfSurjective h ⟨r, hk'⟩, fun j => ?_⟩
  rw [← hp]
  exact (DFunLike.congr_fun (q.liftOfSurjective_comp h ⟨r, hk'⟩) _).trans (he j)

private lemma ext_on {T R : Type} [CommRing T] [CommRing R]
    (φ ψ : T →+* R) (s : Finset T) (hs : Algebra.adjoin ℤ (s : Set T) = ⊤)
    (eq : ∀ x : ↥s, φ x = ψ x) (x) : φ x = ψ x := by
  have h : φ.toIntAlgHom = ψ.toIntAlgHom :=
    AlgHom.ext_of_adjoin_eq_top hs (fun y hy => eq ⟨y, hy⟩)
  exact DFunLike.congr_fun h x


public theorem certTheorem (count : Jacobian.Count.LongJets') (imp : Jacobian.ImplicitWittTransition)
    (proj : OAI.NumberTheory.ABC.Zero.Projection) : TwistCertificateTheorem := by
  intro k F I A _ _ _ _ _ _ _ _ _ _ X
  obtain ⟨S, hS, Λ, T, c, gen, t, y, g, j, hΛ, hT, hsub, hc, hgen, ht, hy, hg, hj, ⟨tab⟩, w⟩ :=
    prepare X
  refine ⟨S, hS, fun B => ?_⟩
  obtain ⟨m, hpos, h⟩ := uniform count imp c gen t _ _ _ tab
    (fun a => Classical.choice (w a)) B
  refine ⟨m, hpos, ?_⟩
  filter_upwards [h] with n hn
  intro U κ
  obtain ⟨d, hd⟩ := hΛ.out
  have hs := internal hΛ (κ.comp Λ.val.toRingHom) (fun x : ↥d => x.val)
    (fun x => (κ x.val).rep) (fun x => Ultrafield.mk_rep _)

  have ev : ∀ᶠ i in U.u, ∃ P Q k',
      Fiber c gen (gen ∘ t) (fun a => gen ∘ y a) (fun a => gen ∘ g a)
        (fun a => gen (j a)) (k' : Λ →+* W (U.p i) (m+1) (U.k' i)) B (n * U.p i ^ m) P Q ∧
      ∀ x : ↥d, k' x.val = (κ x.val).rep i := by
    filter_upwards [hs] with i hi
    obtain ⟨k', hk⟩ := hi
    obtain ⟨P, Q, e⟩ := hn k'
    exact ⟨P, Q, k', e, hk⟩
  obtain ⟨P, ev⟩ := evChoose ev
  obtain ⟨Q, ev⟩ := evChoose ev
  clear h hn hs w tab
  let C := (2 * Fintype.card I + 1) * n
  have hdeg : ∀ᶠ i in U.u, Deg (wt (U.p i)) (↑(C * U.p i ^ m)) (P i) := by
    filter_upwards [ev] with i hi
    dsimp only [C]
    rw [mul_assoc]
    exact hi.choose_spec.1.degree
  obtain ⟨ex⟩ := exists_indexException proj (ev.mono fun _ h => h.choose_spec.1.ne) hdeg
  refine ⟨⟨P, ex, Q, C, hdeg, ?_, ?_⟩⟩
  · filter_upwards [ev] with i hi
    dsimp only [C]
    rw [mul_assoc (2 * Fintype.card I + 1)]
    exact hi.choose_spec.1.cost
  intro R _ _ r S' hS' φ hcomm hr

  have sub : T ≤ S'.restrictScalars ℤ := fun _ hx => Algebra.adjoin_le hS' (hsub hx)
  let incl : T →+* S' := (Subalgebra.inclusion sub).toRingHom
  let l (i) := W.map (p := U.p i) (s := m+1) (algebraMap (U.k' i) (R i))
  have ev' := internal hT (φ.comp incl)
    (Sum.elim gen (fun x : ↥d => c x.val))
    (Sum.elim (fun x i => r i x) (fun x i => l i ((κ x.val).rep i))) (by
      rintro (x|x)
      · change Ultrafield.mk (fun i => r i x) = φ (incl (gen x))
        have hval : (incl (gen x) : F) = x := hgen _
        rw [← hr, hval]
      · have eq : incl (c x.val) = algebraMap _ S' (x.val : k) := Subtype.ext (hc _)
        change Ultrafield.mk (fun i => l i ((κ x.val).rep i)) = φ (incl (c x.val))
        rw [eq, hcomm, ← Ultrafield.map_mk, Ultrafield.mk_rep])
  filter_upwards [ev, ev'] with i hi hi' a
  obtain ⟨k', hf, hk⟩ := hi
  obtain ⟨r', hr'⟩ := hi'
  have agree : ∀ x, l i (k' x) = r' (c x) :=
    ext_on ((l i).comp k') (r'.comp c) d hd (fun x => by
      rw [RingHom.comp_apply, hk]
      exact (hr' (.inr x)).symm)
  have gen_agree (x : ↥S) : r' (gen x) = r i x := hr' (.inl x)
  simpa only [Function.comp_def, gen_agree, ht, hy, hg, hj]
    using hf.identity r' agree a

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
