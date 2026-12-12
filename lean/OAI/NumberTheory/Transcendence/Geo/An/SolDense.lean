module

public import OAI.NumberTheory.Transcendence.Geo.An.InvariantCover
public import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.IntegralFunction
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Density and connectivity — integral affine case

Over an embedded field in the complex numbers, nonempty Zariski opens are
analytically dense. If the field is algebraically closed, rational points are dense.
Over the complex numbers, the solution space is connected.

By Noether normalization and passing to a Galois closure we reduce to a finite
group cover of affine space. It is open as a quotient with orbit fibers; this
gives the density assertions. For connectivity, we show a clopen cannot cut a
fiber, by tracing regular functions multiplied by the clopen indicator.
-/

noncomputable section

open Function Filter Set Topology

namespace OAI.NumberTheory.Transcendence.Sol

variable {k R A : Type} [Field k] [CommRing R] [CommRing A] [Algebra k R] [Algebra k A]
  (σ : k →+* ℂ)

open AlgebraicGeometry CategoryTheory in
public lemma proper_comp (f : R →ₐ[k] A) (hf : f.toRingHom.IsIntegral) :
    IsProperMap (fun x : Sol σ A => x.comp f) := by
  let g := Sp.map f.toRingHom
  have : IsIntegralHom g :=
    (IsIntegralHom.SpecMap_iff (φ := CommRingCat.ofHom f.toRingHom)).mpr hf
  have w : g ≫ Sp.map (algebraMap k R) = Sp.map (algebraMap k A) :=
    (Sp.map_comp _ _).symm.trans (congrArg Sp.map (RingHom.ext f.commutes))
  have e : (fun x : Sol σ A => x.comp f) =
      (ptHomeo σ R).symm ∘ g.an w ∘ ptHomeo σ A := by
    funext x
    apply (ptHomeo σ R).injective
    rw [Function.comp_apply, Homeomorph.apply_symm_apply]
    exact Subtype.ext (pt_comp ..)
  rw [e]
  exact (ptHomeo σ R).symm.isProperMap.comp
    ((g.isProperMap_an w).comp (ptHomeo σ A).isProperMap)

public lemma surj_comp_integral {L : Type} [Field L] [IsAlgClosed L]
    (σ : k →+* L) (f : R →ₐ[k] A) (hf : f.toRingHom.IsIntegral)
    (hinj : Injective f) : Surjective (fun x : Sol σ A => x.comp f) := by
  intro y
  obtain ⟨x,e⟩ := lift_algClosed_of_integral hf y.toRingHom
    ((RingHom.injective_iff_ker_eq_bot f.toRingHom).mp hinj ▸ bot_le)
  have he (a) : x (f a) = y a := DFunLike.congr_fun e _
  refine ⟨⟨x, fun c => ?_⟩,Sol.ext he⟩
  rw [← f.commutes, he, y.commutes]

variable (R)

def NZ : Prop := ∀ r : R, r ≠ 0 → Dense {x : Sol σ R | x r ≠ 0}

def BasePts : Prop := Dense {x : Sol σ R | ∃ y : Sol (RingHom.id k) R, ∀ r, x r = σ (y r)}

def Rep : Prop :=
  ∀ F : Sol σ R → ℂ, Continuous F → ∀ p : Polynomial R, p.Monic →
    (∀ x, p.eval₂ x.toRingHom (F x) = 0) →
    ∃ r : R, ∀ x, F x = x r

variable {R}

namespace Orbit

variable [Algebra R A] [IsScalarTower k R A] {σ}

local notation "G" => A ≃ₐ[R] A

def res (R : Type) [CommRing R] [Algebra k R] [Algebra R A] [IsScalarTower k R A]
    (x : Sol σ A) : Sol σ R :=
  x.comp (IsScalarTower.toAlgHom ..)

def act (g : G) (x : Sol σ A) : Sol σ A :=
  x.comp (g.toAlgHom.restrictScalars k)

theorem continuous_act (g : G) : Continuous (act (σ := σ) g) := continuous_comp _

theorem res_act (g : G) (x : Sol σ A) : res R (act g x) = res R x :=
  Sol.ext fun _ => congrArg x (g.commutes _)

variable [Finite (A ≃ₐ[R] A)] [Algebra.IsInvariant R A (A ≃ₐ[R] A)]

theorem orbit {x y : Sol σ A} (e : res R x = res R y) :
    ∃ g : G, act g x = y := by
  obtain ⟨g,h⟩ := invariant_transitive x.toRingHom y.toRingHom
    (R := R) (congrArg Sol.toRingHom e)
  exact ⟨g,Sol.ext h⟩

theorem open_res (hq : IsQuotientMap (res R (σ := σ) (A := A))) :
    IsOpenMap (res R (σ := σ) (A := A)) := by
  intro U hU
  apply hq.isOpen_preimage.1
  rw [show res R ⁻¹' (res R '' U) = ⋃ g : G, (act g) ⁻¹' U from ?_]
  · exact isOpen_iUnion fun g => hU.preimage (continuous_act g)
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨y,hy,e⟩ =>
      by obtain ⟨g,rfl⟩ := orbit e.symm; exact ⟨g,hy⟩,
    fun ⟨g,hg⟩ => ⟨_,hg,res_act g x⟩⟩

variable [Algebra.IsIntegral R A] (hq : IsQuotientMap (res R (σ := σ) (A := A)))

include hq in
theorem nz [Nontrivial R] [IsDomain A] (hn : NZ R σ) : NZ A σ := by
  intro a ha
  obtain ⟨r,hr,hd⟩ := (Algebra.IsIntegral.isIntegral (R := R) a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha)
  refine Dense.mono ?_ ((hn r hr).preimage (open_res hq))
  intro x hx h
  apply hx
  have := map_dvd x hd
  rw [h, zero_dvd_iff] at this
  exact this

include hq in
theorem basePts [IsAlgClosed k] (hinj : Injective (algebraMap R A))
    (hb : BasePts R σ) : BasePts A σ := by
  refine Dense.mono ?_ (Dense.preimage hb (open_res hq))
  rintro x ⟨y,hy⟩
  obtain ⟨u,rfl⟩ := surj_comp_integral _ (IsScalarTower.toAlgHom k R A)
    (Algebra.IsIntegral.isIntegral) hinj y
  let z := (u.map σ).ofEq (RingHom.comp_id _)
  obtain ⟨g,rfl⟩ := orbit (x := z) (R := R) (Sol.ext hy).symm
  exact ⟨u.comp (g.toAlgHom.restrictScalars k), fun _ => rfl⟩

include hq

/-- If all continuous integral functions on the base are representable,
any invariant continuous function on the cover which pointwise takes the value
of one of finitely many elements is also representable. -/
theorem represented (hr : Rep R σ) (F : Sol σ A → ℂ) (hc : Continuous F)
    (hi : ∀ g : G, ∀ x, F (act g x) = F x)
    {ι : Type} [Fintype ι] (b : ι → A) (hb : ∀ x, ∃ i, F x = x (b i)) :
    ∃ a : A, ∀ x, F x = x a := by
  classical
  choose j hj using hq.surjective
  have e : (F ∘ j) ∘ res R = F := funext fun x => by
    obtain ⟨g,hg⟩ := orbit (hj (res R x))
    exact (hi g _).symm.trans (congrArg F hg)
  have hc' : Continuous (F ∘ j) := hq.continuous_iff.mpr (e.symm ▸ hc)
  choose p hp hp0 using fun i => Algebra.IsIntegral.isIntegral (R := R) (b i)
  have hm : (∏ i, p i).Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => hp i)
  have he (x : Sol σ R) :
      (∏ i, p i).eval₂ x.toRingHom ((F ∘ j) x) = 0 := by
    obtain ⟨y,rfl⟩ := hq.surjective x
    obtain ⟨i,hi⟩ := hb y
    rw [show (F ∘ j) (res R y) = F y from congrFun e y, hi, Polynomial.eval₂_finsetProd]
    refine Finset.prod_eq_zero (Finset.mem_univ i)
      (((p i).hom_eval₂ (algebraMap R A) y.toRingHom (b i)).symm.trans ?_)
    rw [hp0, map_zero]
  obtain ⟨r,er⟩ := hr _ hc' _ hm he
  exact ⟨algebraMap R A r, fun x => (congrFun e.symm x).trans (er _)⟩

theorem preconnected [IsDomain A] [CharZero A] (hn : NZ A σ) (hr : Rep R σ) :
    PreconnectedSpace (Sol σ A) := by
  classical
  let := Fintype.ofFinite (G)
  rw [preconnectedSpace_iff_clopen]
  intro s hs
  let I (x : Sol σ A) := {g : G | act g x ∈ s}.toFinset
  have hI (x) : ∀ᶠ y in 𝓝 x, I y = I x := by
    have e (g : G) : ∀ᶠ y in 𝓝 x, act g y ∈ s ↔ act g x ∈ s := by
      by_cases h : act g x ∈ s
      · exact ((continuous_act g).continuousAt.eventually
          (hs.isOpen.eventually_mem h)).mono fun _ hy => iff_of_true hy h
      · exact ((continuous_act g).continuousAt.eventually
          (hs.compl.isOpen.eventually_mem h)).mono fun _ hy => iff_of_false hy h
    filter_upwards [eventually_all.mpr e] with y hy
    ext; simp [I,hy]
  let b (a : A) (t : Finset (G)) := ∑ g ∈ t, g a
  have equal (a : A) : ∃ c, ∀ x, b a (I x) = c := by
    let F (x : Sol σ A) := ∑ g : G, s.indicator (fun y => y a) (act g x)
    have hv (x) : F x = x (b a (I x)) := by
      have e : I x = Finset.univ.filter (fun g => act g x ∈ s) := by ext; simp [I]
      rw [e]
      unfold b
      rw [map_sum, Finset.sum_filter]
      rfl
    have hc : Continuous F := continuous_finsetSum _ fun g _ =>
      (hs.continuous_indicator (continuous_apply a)).comp (continuous_act g)
    have hi (g : G) (x) : F (act g x) = F x :=
      Equiv.sum_comp (Equiv.mulLeft g) (fun h => s.indicator (fun y => y a) (act h x))
    obtain ⟨c,e⟩ := represented hq hr F hc hi (b a) (fun x => ⟨_,hv x⟩)
    refine ⟨c, fun x => ?_⟩
    by_contra h
    have hd := hn _ (sub_ne_zero.mpr h) x
    obtain ⟨y, (hy : y _ ≠ 0), ey⟩ :=
      ((mem_closure_iff_frequently.mp hd).and_eventually (hI x)).exists
    exact hy (by rw [map_sub, ← ey, ← hv, e, sub_self])
  rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact Or.inl h
  refine Or.inr (eq_univ_of_forall fun y => ?_)
  let f (g : G) := g.toAlgHom.toRingHom
  have e (a) : b a (I x) = b a (I y) := by
    obtain ⟨_,h⟩ := equal a
    exact (h x).trans (h y).symm
  have h : (1 : G) ∈ I x := Set.mem_toFinset.mpr hx
  obtain ⟨g,hg,eg⟩ := match_ringHom_of_sum f f e h
  have : g = 1 := AlgEquiv.ext (DFunLike.congr_fun eg :)
  subst g
  exact (Set.mem_toFinset.mp hg :)

end Orbit

theorem cover_results [CharZero R] [IsDomain R] [IsDomain A]
    [Algebra R A] [IsScalarTower k R A]
    (hc : HasInvariantCover R A) (hn : NZ R σ) :
    NZ A σ ∧
    (IsAlgClosed k → BasePts R σ → BasePts A σ) ∧
    (Rep R σ → PreconnectedSpace (Sol σ A)) := by
  obtain ⟨B,_,_,i,_,hint,hinj,_,_,hi,hi'⟩ := hc
  let := Algebra.compHom B (algebraMap k R)
  have : IsScalarTower k R B := .of_algebraMap_eq (fun _ => rfl)
  have : CharZero B := ⟨fun _ _ e => Nat.cast_injective (R := R)
    (hinj (by simpa only [map_natCast] using e))⟩
  have hq : IsQuotientMap (Orbit.res R (σ := σ) (A := B)) :=
    (proper_comp σ (IsScalarTower.toAlgHom k R B) hint.1).isClosedMap.isQuotientMap
      (continuous_comp _) (surj_comp_integral σ (IsScalarTower.toAlgHom k R B) hint.1 hinj)
  have hn' := Orbit.nz hq hn
  let g := i.restrictScalars k
  have hd := (surj_comp_integral σ g hi' hi).denseRange
  refine ⟨fun a ha => ?_, fun _ h => ?_, fun hr => ?_⟩
  · have h := hd.dense_image (continuous_comp _) (hn' _ ((map_ne_zero_iff i hi).mpr ha))
    exact h.mono (by rintro _ ⟨x,hx,rfl⟩; exact hx)
  · refine Dense.mono ?_ (hd.dense_image (continuous_comp _) (Orbit.basePts hq hinj h))
    rintro _ ⟨x,⟨y,hy⟩,rfl⟩
    exact ⟨y.comp g, fun _ => hy _⟩
  · have := Orbit.preconnected hq hn' hr
    exact hd.preconnectedSpace (continuous_comp _)

section poly

open MvPolynomial

variable {ι : Type} {L : Type} [CommRing L]

def solOf (σ : k →+* L) (x : ι → L) : Sol σ (MvPolynomial ι k) :=
  ⟨eval₂Hom σ x, fun _ => eval₂Hom_C ..⟩

theorem continuous_solOf : Continuous (solOf σ (ι := ι)) := by
  rw [continuous_iff]
  intro p
  change Continuous (fun x => eval₂Hom σ x p)
  induction p using MvPolynomial.induction_on with
  | C => simp [continuous_const]
  | add p q hp hq => simpa using! hp.add hq
  | mul_X p i hp => simpa using! hp.mul (_root_.continuous_apply i)

theorem surj_solOf : Surjective (solOf σ (ι := ι)) := by
  intro x
  refine ⟨fun i => x (X i), Sol.ext fun p => ?_⟩
  suffices e : eval₂Hom σ (fun i => x (X i)) = x.toRingHom by
    exact (DFunLike.congr_fun e p :)
  ext a
  · rw [RingHom.comp_apply, eval₂Hom_C]
    exact (x.commutes _).symm
  · exact eval₂_X ..

theorem poly_nz : NZ (MvPolynomial ι k) σ := by
  intro p hp x
  obtain ⟨x,rfl⟩ := surj_solOf σ x
  rw [mem_closure_iff_frequently]
  by_contra! he
  have h := (continuous_solOf σ).continuousAt.eventually he
  rw [nhds_pi] at h
  obtain ⟨s,t,ht,he⟩ := mem_pi'.mp h
  apply hp
  apply MvPolynomial.map_injective σ σ.injective
  rw [map_zero]
  apply MvPolynomial.funext_set t (fun i => infinite_of_mem_nhds _ (ht i))
  intro y hy
  rw [MvPolynomial.eval_map, map_zero]
  exact of_not_not (he (show y ∈ (s : Set ι).pi t from fun _ _ => hy _ trivial))

theorem poly_rep [Finite ι] : Rep (MvPolynomial ι ℂ) (RingHom.id _) := by
  intro F hc p hm he
  obtain ⟨q,hq⟩ := Analytic.polynomial_of_integral (hc.comp (continuous_solOf _)) hm
    (fun x => he (solOf _ x))
  exact ⟨q, fun x => by obtain ⟨x,rfl⟩ := surj_solOf _ x; exact hq x⟩

open Complex in
public theorem dense_embedding_complex [IsAlgClosed k] : DenseRange σ := by
  have hj : ∃ j, σ j = I := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1:k) (n := 2) (by decide)
    have e : σ z ^ 2 = I ^ 2 := by simp [← map_pow, hz]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
    · exact ⟨_,e⟩
    · exact ⟨-z, by simp [e]⟩
  obtain ⟨j,hj⟩ := hj
  let F (x : ℝ × ℝ) : ℂ := x.1 + x.2 * I
  have hf : Surjective F := fun z => ⟨(z.re,z.im), re_add_im z⟩
  refine Dense.mono ?_ (hf.denseRange.dense_image (by unfold F; fun_prop)
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast))
  rintro _ ⟨_,⟨⟨a,b⟩,rfl⟩,rfl⟩
  exact ⟨a + b * j, by simp [F,hj]⟩

theorem poly_base [IsAlgClosed k] : BasePts (MvPolynomial ι k) σ := by
  refine Dense.mono ?_ ((surj_solOf σ).denseRange.dense_image (continuous_solOf σ)
    (DenseRange.piMap (fun _ => dense_embedding_complex σ)))
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  exact ⟨solOf _ a, (DFunLike.congr_fun (comp_eval₂Hom (RingHom.id _) a σ).symm :)⟩

end poly

variable [IsDomain A]

section
variable [Algebra.FiniteType k A]

theorem density_results :
    NZ A σ ∧
    (IsAlgClosed k → BasePts A σ) ∧
    ((∀ n : ℕ, Rep (MvPolynomial (Fin n) k) σ) → PreconnectedSpace (Sol σ A)) := by
  have : CharZero k := by let := σ.toAlgebra; exact CharZero.of_module ℂ
  obtain ⟨n,g,hg,hi⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral R A := ⟨hi⟩
  have : IsScalarTower k R A := .of_algebraMap_eq (fun _ => (g.commutes _).symm)
  have := Algebra.FiniteType.of_restrictScalars_finiteType k R A
  obtain ⟨h₁,h₂,h₃⟩ := cover_results σ (hasInvariantCover R A hg) (poly_nz σ)
  exact ⟨h₁,fun h => h₂ h (poly_base σ),fun h => h₃ (h n)⟩

/-- Over any complex subfield, principal nonvanishing on an integral affine
variety is analytically dense. -/
public theorem dense_nonvanishing {a : A} (ha : a ≠ 0) :
    Dense {x : Sol σ A | x a ≠ 0} :=
  (density_results σ).1 a ha

/-- Solutions with values in the ground field are dense when it is
algebraically closed. -/
public theorem dense_base_sol [IsAlgClosed k] :
    Dense {x : Sol σ A | ∃ y : Sol (RingHom.id k) A, ∀ r, x r = σ (y r)} :=
  (density_results σ).2.1 ‹_›

end

/-- For an integral finite type algebra over ℂ, the space of complex solutions
is preconnected. -/
public theorem preconnected_sol [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    PreconnectedSpace (Sol (RingHom.id ℂ) A) :=
  (density_results _).2.2 (fun _ => poly_rep)

end OAI.NumberTheory.Transcendence.Sol
