module

public import OAI.NumberTheory.Transcendence.Geo.An.CP
public import Mathlib.Analysis.Meromorphic.Basic

/-!
# Meromorphic points on a punctured disk

Given a meromorphic point (a point with coefficients meromorphic at zero),
its image under a morphism to finite-dimensional projective space always
extends across the puncture with analytic dependence. Here we encode
meromorphic points concretely by a coefficient ring, keeping evaluations
defined everywhere (with no regularity requirements far from the puncture).

This will be used for an algebraicity check at the boundary of a curve.
We can write a developing map in the semiabelian group as the sum
of a holomorphic germ and a monomial in the torus. Writing this sum
over the meromorphic coefficient ring then allows us to apply GAGA.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jac

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Analytic
open Filter Set Topology

namespace MeromorphicPoint

/-- Functions meromorphic at zero, no condition on their value at zero. -/
def meromorphicRing : Subring (ℂ → ℂ) where
  carrier := {f | MeromorphicAt f 0}
  add_mem' := MeromorphicAt.add
  zero_mem' := MeromorphicAt.const _ _
  neg_mem' := MeromorphicAt.neg
  mul_mem' := MeromorphicAt.mul
  one_mem' := MeromorphicAt.const _ _

abbrev R := ↥meromorphicRing

def eval (z : ℂ) : R →+* ℂ where
  toFun f := f.1 z
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

lemma meromorphicAt (f : R) : MeromorphicAt (fun z => eval z f) 0 := f.2

lemma ext {f g : R} (h : ∀ z, eval z f = eval z g) : f = g :=
  Subtype.ext (funext h)

def C₀ : ℂ →+* R where
  toFun c := ⟨fun _ => c, MeromorphicAt.const ..⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma eval_C₀ (z c : ℂ) : eval z (C₀ c) = c := rfl

lemma isUnit {f : R} (h : ∀ z, eval z f ≠ 0) : IsUnit f := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, (meromorphicAt f).inv⟩, ext fun z => mul_inv_cancel₀ (h z)⟩

lemma uniformizer : ∃ t : Rˣ, ∀ z : ℂ, z ≠ 0 → eval z t = z := by
  classical
  let f : R := ⟨Function.update id 0 1, (MeromorphicAt.id _).update _ _⟩
  have hz (z : ℂ) (h : z ≠ 0) : eval z f = z := Function.update_of_ne h _ _
  have hu : IsUnit f := isUnit fun z => by
    obtain rfl | h := eq_or_ne z 0
    · change Function.update id 0 (1 : ℂ) 0 ≠ 0
      simp
    · rwa [hz _ h]
  exact ⟨hu.unit, hz⟩

/-- Modify the parameter away from a punctured neighbourhood. -/
def patch (p : ℂ → ℂ) (hp : id =ᶠ[𝓝[≠] (0 : ℂ)] p) : R →+* R where
  toFun f := ⟨_, (meromorphicAt f).congr (hp.fun_comp fun z => eval z f)⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

lemma exists_patch {f : R} (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), eval z f ≠ 0) :
    ∃ g : R →+* R, IsUnit (g f) ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), (eval z).comp g = eval z := by
  classical
  obtain ⟨z₀,h₀⟩ := h.exists
  let p z := if eval z f ≠ 0 then z else z₀
  have hp : id =ᶠ[𝓝[≠] (0 : ℂ)] p := h.mono (fun _ hz => (ite_eq_left hz).symm)
  refine ⟨patch p hp, isUnit (fun z => ?_), hp.mono (fun z hz => RingHom.ext fun x => ?_)⟩
  · change eval (p z) f ≠ 0
    unfold p
    split <;> assumption
  · exact congrArg (fun z => eval z x) hz.symm

/-- Functions with zero punctured germ form a prime ideal. -/
def vanishing : Ideal R where
  carrier := {f | ∀ᶠ z in 𝓝[≠] (0 : ℂ), eval z f = 0}
  add_mem' {f g} hf hg := by
    simp only [mem_ofPred_eq] at *
    filter_upwards [hf,hg] with z h h'
    rw [map_add, h, h', add_zero]
  zero_mem' := by
    simp only [mem_ofPred_eq]
    exact Eventually.of_forall fun _ => map_zero _
  smul_mem' c _ hf := by
    simp only [mem_ofPred_eq] at *
    filter_upwards [hf] with z h
    rw [smul_eq_mul, map_mul, h, mul_zero]

lemma mem_vanishing {f : R} : f ∈ vanishing ↔ ∀ᶠ z in 𝓝[≠] (0 : ℂ), eval z f = 0 := .rfl

lemma eventually_ne {f : R} (h : f ∉ vanishing) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), eval z f ≠ 0 :=
  (meromorphicAt f).eventually_eq_zero_or_eventually_ne_zero.resolve_left h

lemma prime : vanishing.IsPrime where
  ne_top' h := by
    have hm : (1 : R) ∈ vanishing := h ▸ Submodule.mem_top
    obtain ⟨z,hz⟩ := (mem_vanishing.mp hm).exists
    exact one_ne_zero ((map_one (eval z)).symm.trans hz)
  mem_or_mem' {x y} hm := by
    refine or_iff_not_imp_left.mpr fun hx => ?_
    refine mem_vanishing.mpr ?_
    exact ((eventually_ne hx).and (mem_vanishing.mp hm)).mono fun z h =>
      (mul_eq_zero.mp ((map_mul (eval z) x y).symm.trans h.2)).resolve_left h.1

open PSpace

variable {ι : Type}

/-- Modify a point outside a punctured neighbourhood so that it globally lies
in an affine chart. -/
lemma chart (x : (PSpace ι).pt R) :
    ∃ (i : ι) (y : (PSpace ι).pt R), InChart y i ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), y.map (eval z) = x.map (eval z) := by
  let P : PrimeSpectrum R := ⟨vanishing, prime⟩
  obtain ⟨i, hi⟩ := exists_mem_chart (x.hom P)
  let U : (Sp R).Opens := x.hom ⁻¹ᵁ PSpace.chart i
  obtain ⟨_, ⟨f, rfl⟩, hf, hfU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    (show IsOpen (U.1 : Set (PrimeSpectrum R)) from U.isOpen) P hi
  obtain ⟨g,hu,hg⟩ := exists_patch (eventually_ne hf)
  refine ⟨i, x.map g, ?_, hg.mono fun z hz => by rw [Scheme.pt.map_map, hz]⟩
  intro q _
  suffices Sp.map g q ∈ U from this
  apply hfU
  let q' : PrimeSpectrum R := q
  change g f ∉ q'.asIdeal
  exact fun h => q'.isPrime.ne_top (q'.asIdeal.eq_top_of_isUnit_mem h hu)

lemma meromorphic_vec [Fintype ι] (v : ι → R) :
    MeromorphicAt (fun z i => eval z (v i)) 0 := by
  classical
  let g (i : ι) (z : ℂ) : ι → ℂ := eval z (v i) • Pi.single i (1 : ℂ)
  have : (fun z i => eval z (v i)) = fun z => ∑ i, g i z := by
    ext z i
    simp [g, Finset.sum_apply, Pi.single_apply]
  rw [this]
  apply MeromorphicAt.fun_sum
  exact fun i _ => (meromorphicAt (v i)).smul (.const _ _)

/-- The meromorphic point yields a holomorphic projective germ. -/
theorem extends_cp [Finite ι] (x : (PSpace ι).pt R) :
    ∃ f : ℂ → CP ι, HolAt f 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = x.map (eval z) := by
  cases nonempty_fintype ι
  obtain ⟨i,y,hy,he⟩ := chart x
  have : Nonempty ι := ⟨i⟩
  let v z j := eval z (normVec i y j)
  have hr z : Rep (y.map (eval z)) (v z) := hy.rep.map _
  obtain ⟨n,g,hg,heq⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp
    (show MeromorphicAt v 0 from meromorphic_vec _)
  have hng : ¬∀ᶠ z in 𝓝 0, g z = 0 := by
    intro hz
    obtain ⟨z,he',hz'⟩ := (heq.and (hz.filter_mono nhdsWithin_le_nhds)).exists
    exact CP.rep_ne_zero (hr z) (by rw [he',hz',smul_zero])
  obtain ⟨m,h,ha,h0,hh⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hng
  refine ⟨CP.proj ∘ h, (CP.regAt_proj h0).comp (holAt_iff.mpr ha), ?_⟩
  filter_upwards [he, heq, hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with z hz hv ht hn
  have r : (z - 0)^n * (z - 0)^m ≠ 0 := by
    have : z ≠ 0 := hn
    rw [sub_zero]
    exact mul_ne_zero (zpow_ne_zero _ this) (pow_ne_zero _ this)
  have hp := CP.rep_smul (hr z) (inv_ne_zero r)
  rw [hz, hv, ht, ← mul_smul ((z - 0)^n), inv_smul_smul₀ r] at hp
  exact CP.proj_of_rep hp

lemma affine {A : Type} [CommRing A] (f : ℂ → (Sp A).pt ℂ) (hf : HolAt f 0) :
    ∃ x : (Sp A).pt R, ∀ z, x.map (eval z) = f z := by
  let φ : A →+* R := {
    toFun a := ⟨_, ((Sp.regAt_point_iff.mp hf).apply a).analyticAt.meromorphicAt⟩
    map_zero' := ext fun z => map_zero (f z).toRingHom
    map_one' := ext fun z => map_one (f z).toRingHom
    map_add' a b := ext fun z => map_add (f z).toRingHom a b
    map_mul' a b := ext fun z => map_mul (f z).toRingHom a b
  }
  refine ⟨Sp.pt φ, fun z => ?_⟩
  rw [Sp.pt_map, show (eval z).comp φ = (f z).toRingHom from RingHom.ext fun _ => rfl, Sp.pt_toRingHom]

lemma of_hol {X : Scheme} (f : ℂ → X.pt ℂ) (hf : HolAt f 0) :
    ∃ x : X.pt R, (∀ᶠ z in 𝓝 (0 : ℂ), x.map (eval z) = f z) ∧ ∀ z, x.map (eval z) ∈ range f := by
  classical
  obtain ⟨A,_,j,_,y,hy⟩ := (f 0).exists_affine
  let g z := if h : f z ∈ range j.pt then h.choose else y
  have hnear : f =ᶠ[𝓝 0] fun z => j.pt (g z) := by
    filter_upwards [hf.continuousAt.eventually
      (j.isOpenEmbedding_pt.isOpen_range.eventually_mem (show f 0 ∈ range j.pt from ⟨y,hy⟩))]
      with z hz
    dsimp [g]
    rw [dite_eq_left hz]
    exact hz.choose_spec.symm
  obtain ⟨x,hx⟩ := affine g (j.regAt_pt_comp_iff.mp (hf.congr hnear))
  refine ⟨j.pt x, hnear.mono fun z h => ?_, fun z => ?_⟩
  · rw [← Scheme.pt.pt_map, hx]; exact h.symm
  · rw [← Scheme.pt.pt_map, hx]
    by_cases h : f z ∈ range j.pt
    · exact ⟨z, by simpa only [g, dite_eq_left h] using h.choose_spec.symm⟩
    · exact ⟨0, by simpa only [g, dite_eq_right h] using hy.symm⟩

lemma eval_base (z : ℂ) :
    (Sp.pt C₀).map (eval z) = Sp.pt (.id ℂ) := by
  rw [Sp.pt_map]
  rfl

/-- A holomorphic disk germ defines a meromorphic point in the given fiber. -/
lemma of_hol_base {X : Scheme} (π : X ⟶ Sp ℂ) (f : ℂ → X.pt ℂ)
    (hf : HolAt f 0) (hb : ∀ z, π.pt (f z) = Sp.pt (.id ℂ)) :
    ∃ x : X.pt R, π.pt x = Sp.pt C₀ ∧ ∀ᶠ z in 𝓝 (0 : ℂ), x.map (eval z) = f z := by
  obtain ⟨x,hx,hr⟩ := of_hol f hf
  refine ⟨x, ?_, hx⟩
  rw [← Sp.pt_toRingHom (π.pt x)]
  congr 1
  apply RingHom.ext
  intro c
  apply ext
  intro z
  obtain ⟨w,hw⟩ := hr z
  rw [← RingHom.comp_apply, ← Sp.toRingHom_map, ← Scheme.pt.pt_map, ← hw, hb, Sp.toRingHom_pt]
  rfl

end MeromorphicPoint

end OAI.NumberTheory.Transcendence.MixedTate.Jac
