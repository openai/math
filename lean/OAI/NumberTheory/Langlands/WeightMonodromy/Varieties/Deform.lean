module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Moving one transcendental coordinate

For Paper 7, `cor:varieties`. Given a local-field point on a scheme
of finite type over ℤ, we can move any one transcendental coordinate
linearly on a sufficiently small disc, retaining all existing relations.
We don't require smooth or étale coordinates. This file is more general,
with any augmented Banach algebra in place of functions on the disc.
-/

open Polynomial Filter Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Varieties

/-! ### Root continuity in Banach algebras -/

section

variable (K : Type) [NontriviallyNormedField K] {A : Type} [NormedCommRing A]
    [NormedAlgebra K A]

private theorem strict {s : Finset ℕ} (c : s → A) (x : A) :
    ∃ L : (s → A) × A →L[K] A,
      HasStrictFDerivAt (fun p : (s → A) × A => ∑ i, p.1 i * p.2 ^ (i : ℕ)) L (c, x) ∧
      ∀ y, L (0, y) = (∑ i, c i * (i : ℕ) * x ^ ((i : ℕ) - 1)) * y := by
  let t : (s → A) × A →L[K] A := .snd ..
  let z (i : s) : (s → A) × A →L[K] A := ContinuousLinearMap.proj i ∘L (.fst ..)
  refine ⟨∑ i, (c i • (((i : ℕ) • x ^ ((i : ℕ) - 1)) • t) + x ^ (i : ℕ) • z i),
    ?_, ?_⟩
  · refine HasStrictFDerivAt.fun_sum (A := fun (i : s) (p : (s → A) × A) =>
       p.1 i * p.2 ^ (i : ℕ)) ?_
    intro i _
    exact (z i).hasStrictFDerivAt.mul (x := (c, x)) (t.hasStrictFDerivAt.pow (x := (c, x)) (i : ℕ))
  · intro y
    simp [t, z, Finset.sum_mul, mul_assoc]

variable [CompleteSpace A]
include K

private theorem vertical {D : A →L[K] A} {a : A} (ha : IsUnit a)
    (h : ∀ y, D y = a * y) : D.IsInvertible := by
  obtain ⟨u, rfl⟩ := ha
  have b : Function.Bijective D := by rw [funext h]; exact u.mulLeft_bijective
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr b.1)
    (LinearMap.range_eq_top.mpr b.2), rfl⟩

variable {R : Type} [CommRing R] {f : R →+* A} {x : A} {P : R[X]}
variable {ι : Type} {l : Filter ι}

/-- As coefficients vary, a root tending to a given simple root. -/
public theorem tendsto_root (hx : eval₂ f x P = 0)
    (hu : IsUnit (eval₂ f x (derivative P))) (c : ι → P.support → A)
    (hc : ∀ i, Tendsto (fun j => c j i) l (𝓝 (f (P.coeff i)))) :
    ∃ y : ι → A, Tendsto y l (𝓝 x) ∧
      ∀ᶠ j in l, ∑ i, c j i * y j ^ (i : ℕ) = 0 := by
  let b (i : P.support) := f (P.coeff i)
  obtain ⟨L, hd, hL⟩ := strict K b x
  have d : eval₂ f x (derivative P) =
      ∑ i, b i * (i : ℕ) * x ^ ((i : ℕ) - 1) := by
    suffices eval₂ f x (derivative P) =
        ∑ i ∈ P.support, f (P.coeff i) * i * x ^ (i - 1) by
      rw [this, ← Finset.sum_attach]
      rfl
    conv_lhs => arg 3; rw [← P.sum_monomial_eq]
    simp [Polynomial.sum, derivative_monomial, eval₂_finsetSum]
  rw [d] at hu
  have v : (L ∘L (.inr ..)).IsInvertible := vertical K hu hL
  have t : Tendsto c l (𝓝 b) := tendsto_pi_nhds.mpr hc
  refine ⟨_, (hd.tendsto_implicitFunctionOfProdDomain v).comp t, ?_⟩
  rw [eval₂_eq_sum, Polynomial.sum, ← Finset.sum_attach] at hx
  exact (t.eventually (hd.eventually_apply_implicitFunctionOfProdDomain v)).mono fun _ e =>
    e.trans hx

public theorem tendsto_root₂ (hx : eval₂ f x P = 0)
    (hu : IsUnit (eval₂ f x (derivative P))) {g : ι → R →+* A}
    (hg : ∀ r, Tendsto (fun j => g j r) l (𝓝 (f r))) :
    ∃ y : ι → A, Tendsto y l (𝓝 x) ∧
      ∀ᶠ j in l, eval₂ (g j) (y j) P = 0 := by
  obtain ⟨y, t, h⟩ := tendsto_root K hx hu (fun j i => g j (P.coeff i)) (fun i => hg _)
  refine ⟨y, t, h.mono fun j e => ?_⟩
  rw [eval₂_eq_sum, Polynomial.sum, ← Finset.sum_attach]
  exact e

/-- Density criterion for algebraics in complete extensions. -/
public theorem mem_closure_algebraic [CompleteSpace K] [Algebra R K]
    (F : Type) [Field F] [Algebra F K]
    (hf : ∀ z, algebraMap F K z ∈ closure (Set.range (algebraMap R K)))
    {x : K} (hx : IsSeparable F x) :
    x ∈ closure {y | IsAlgebraic R y} := by
  let p := minpoly F x
  have approx (z : F) : ∃ u : ℕ → R, Tendsto (fun n => algebraMap R K (u n)) atTop
      (𝓝 (algebraMap F K z)) := by
    obtain ⟨v, hv, t⟩ := mem_closure_iff_seq_limit.mp (hf z)
    choose u hu using show ∀ n, ∃ r, algebraMap R K r = v n from hv
    exact ⟨u, by simp only [hu]; exact t⟩
  choose u hu using fun i : p.support => approx (p.coeff i)
  let c := fun n i => algebraMap R K (u i n)
  have hp := minpoly.aeval F x
  obtain ⟨y, t, h⟩ := tendsto_root K (show eval₂ (algebraMap F K) x p = 0 from hp)
    (isUnit_iff_ne_zero.mpr <| Separable.aeval_derivative_ne_zero hx hp) c hu
  apply mem_closure_of_tendsto t
  have lc : p.coeff p.natDegree ≠ 0 := by
    rw [(show p.Monic from minpoly.monic hx.isIntegral).coeff_natDegree]
    exact one_ne_zero
  let j : p.support := ⟨p.natDegree, mem_support_iff.mpr lc⟩
  have tail := (hu j).eventually (eventually_ne_nhds <| (_root_.map_ne_zero _).mpr lc)
  filter_upwards [h, tail] with n hn tn
  refine ⟨∑ i : p.support, monomial i (u i n), ?_, ?_⟩
  · intro e
    apply tn
    have : u j n = 0 := by
      simpa only [finsetSum_coeff, coeff_monomial, Subtype.val_inj, coeff_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] using congrArg (fun q : R[X] => q.coeff j) e
    rw [this, map_zero]
  · rw [aeval_def, eval₂_finsetSum]
    simp only [eval₂_monomial]
    exact hn

end

/-! ### Clearing denominators -/

variable {S : Type} [CommRing S]

private lemma degreeWF : WellFounded (fun p q : S[X] => p.degree < q.degree) :=
  wellFounded_lt.onFun

-- To lift all relations it suffices to lift one of minimal degree
-- and ensure its leading coefficient stays regular.
private lemma lift_relations [IsDomain S] {K A : Type} [Field K] [CommRing A]
    {i : S →+* K} {x : K} {P : S[X]} (hn : P ≠ 0)
    (hp : eval₂ i x P = 0) (hm : ∀ q : S[X], q ≠ 0 → eval₂ i x q = 0 → P.degree ≤ q.degree)
    {g : S →+* A} {y : A} (hu : IsUnit (g P.leadingCoeff)) (hy : eval₂ g y P = 0) (q : S[X]) :
    eval₂ i x q = 0 → eval₂ g y q = 0 := by
  induction q using degreeWF.induction with
  | h q ih =>
    by_cases hq : q = 0
    · simp [hq]
    intro hz
    have a := leadingCoeff_ne_zero.mpr hn
    let r := C P.leadingCoeff * q - monomial (q.natDegree - P.natDegree) q.leadingCoeff * P
    have hdeg : r.degree < q.degree := by
      rw [← degree_C_mul (p := q) a]
      apply degree_sub_lt_left
      · rw [degree_C_mul a, degree_mul, degree_monomial _ (leadingCoeff_ne_zero.mpr hq),
          degree_eq_natDegree hn, ← Nat.cast_add, Nat.sub_add_cancel
            (natDegree_le_natDegree (hm q hq hz)), degree_eq_natDegree hq]
      · exact mul_ne_zero (C_ne_zero.mpr a) hq
      · simp [leadingCoeff_mul, mul_comm]
    have e := ih r hdeg (by simp [r, eval₂_sub, eval₂_mul, hz, hp])
    rwa [show eval₂ g y r = g P.leadingCoeff * eval₂ g y q by
        simp [r, eval₂_sub, eval₂_mul, hy], hu.mul_right_eq_zero] at e

private lemma push_eval {R A : Type} [CommRing R] [CommRing A]
    (i : S →+* R) (j : R →+* A) (x : R) (p : S[X]) :
    j (eval₂ i x p) = eval₂ (j.comp i) (j x) p := by
  rw [← eval₂_map, eval₂_hom, eval₂_eq_eval_map]

/-! ### Filtered deformations -/

variable {K A : Type} [NontriviallyNormedField K] [NormedCommRing A] [NormedAlgebra K A]

private structure Arc (ε : A →ₐ[K] K) (i : S →+* K) (g : K → S →+* A) : Prop where
  lim (r : S) : Tendsto (fun t => g t r) (𝓝 0) (𝓝 (algebraMap K A (i r)))
  aug : ∀ᶠ t in 𝓝 0, ε.toRingHom.comp (g t) = i

variable {ε : A →ₐ[K] K} {i : S →+* K} {g : K → S →+* A}

private lemma Arc.poly (a : Arc ε i g) {x : K} {y : K → A}
    (ty : Tendsto y (𝓝 0) (𝓝 (algebraMap K A x)))
    (hy : ∀ᶠ t in 𝓝 0, ε (y t) = x) :
    Arc ε (eval₂RingHom i x) (fun t => eval₂RingHom (g t) (y t)) := by
  constructor
  · intro p
    change Tendsto (fun t => eval₂ (g t) (y t) p) _ (𝓝 (algebraMap K A (eval₂ i x p)))
    rw [push_eval]
    simp only [eval₂_eq_sum, Polynomial.sum]
    exact tendsto_finsetSum _ fun n _ => (a.lim _).mul (ty.pow n)
  · filter_upwards [a.aug, hy] with t h h'
    apply RingHom.ext
    intro p
    change ε.toRingHom (eval₂ _ _ p) = eval₂ i x p
    rw [push_eval, h, show ε.toRingHom (y t) = x from h']

private lemma Arc.lift (a : Arc ε i g)
    (hk : ∀ᶠ t in 𝓝 0, RingHom.ker i ≤ RingHom.ker (g t)) :
    ∃ u, Arc ε i.range.subtype u ∧
      ∀ᶠ t in 𝓝 0, (u t).comp i.rangeRestrict = g t := by
  classical
  have aux (t : K) (h : RingHom.ker i ≤ RingHom.ker (g t)) :
      RingHom.ker i.rangeRestrict ≤ RingHom.ker (g t) :=
    fun _ h0 => h (congrArg Subtype.val (RingHom.mem_ker.mp h0))
  let u t := if h : RingHom.ker i ≤ RingHom.ker (g t) then
    RingHom.liftOfSurjective _ i.rangeRestrict_surjective ⟨g t, aux t h⟩
    else (algebraMap K A).comp i.range.subtype
  have hu : ∀ᶠ t in 𝓝 0, (u t).comp i.rangeRestrict = g t := by
    filter_upwards [hk] with t ht
    simp only [u, dite_eq_left ht, RingHom.liftOfSurjective_comp]
  refine ⟨u, ⟨?_, ?_⟩, hu⟩
  · intro z
    obtain ⟨r, rfl⟩ := i.rangeRestrict_surjective z
    exact (a.lim r).congr' (hu.mono fun _ h => RingHom.congr_fun h.symm r)
  · filter_upwards [a.aug, hu] with t ht h
    apply RingHom.ext
    intro z
    obtain ⟨r, rfl⟩ := i.rangeRestrict_surjective z
    rw [← h] at ht
    exact RingHom.congr_fun ht r

private lemma Arc.poly_extend [IsDomain S] [CharZero S] [CompleteSpace A]
    (a : Arc ε i g) (hi : Function.Injective i) (hε : Continuous ε) (x : K) :
    ∃ y : K → A,
      Arc ε (eval₂RingHom i x) (fun t => eval₂RingHom (g t) (y t)) ∧
      ∀ᶠ t in 𝓝 0,
        RingHom.ker (eval₂RingHom i x) ≤ RingHom.ker (eval₂RingHom (g t) (y t)) := by
  let s := {p : S[X] | p ≠ 0 ∧ eval₂ i x p = 0}
  by_cases! h : ¬ s.Nonempty
  · refine ⟨fun _ => algebraMap K A x, a.poly tendsto_const_nhds
      (Eventually.of_forall fun _ => ε.commutes _), Eventually.of_forall fun t q hq => ?_⟩
    rw [show q = 0 from not_not.mp fun hne => h ⟨q, hne, hq⟩]
    exact Ideal.zero_mem _
  let p := degreeWF.min s h
  obtain ⟨hn, hp⟩ : p ∈ s := degreeWF.min_mem _ _
  have hm (q : S[X]) (hne : q ≠ 0) (hq : eval₂ i x q = 0) : p.degree ≤ q.degree :=
    le_of_not_gt (degreeWF.not_lt_min s ⟨hne, hq⟩)
  have hd : eval₂ i x (derivative p) ≠ 0 := by
    have pos : 0 < p.degree := by
      rw [← degree_map_eq_of_injective hi]
      rw [eval₂_eq_eval_map] at hp
      exact degree_pos_of_root ((Polynomial.map_ne_zero_iff hi).mpr hn) hp
    have hne : derivative p ≠ 0 :=
      derivative_eq_zero.not.mpr (natDegree_pos_iff_degree_pos.mpr pos).ne'
    exact fun hz => (degree_derivative_lt hn).not_ge (hm _ hne hz)
  let k := algebraMap K A
  obtain ⟨y, ty, hy⟩ := tendsto_root₂ K (f := k.comp i) (x := k x) (P := p)
    (by rw [← push_eval, hp, map_zero])
    (by rw [← push_eval]; exact hd.isUnit.map k)
    (g := g) a.lim
  refine ⟨y, a.poly ty ?_, ?_⟩
  · -- ε-evaluation stays in a fixed finite set.
    let B := {z | z ∈ (p.map i).roots} \ {x}
    have cl : IsClosed B := (p.map i).roots.finite_toSet.sdiff.isClosed
    have t : Tendsto (ε.toRingHom ∘ y) (𝓝 0) (𝓝 x) := by
      have t := (hε.tendsto _).comp ty
      rw [show ε (k x) = x from ε.commutes x] at t
      exact t
    have hB : x ∈ Bᶜ := by simp [B]
    filter_upwards [a.aug, hy, t (cl.isOpen_compl.mem_nhds hB)] with t ht hy h
    have hz := congrArg ε.toRingHom hy
    rw [push_eval, ht, map_zero, eval₂_eq_eval_map] at hz
    exact not_not.mp fun ne => h ⟨(mem_roots ((Polynomial.map_ne_zero_iff hi).mpr hn)).mpr hz, ne⟩
  · have ne := (Function.Injective.ne hi) (leadingCoeff_ne_zero.mpr hn)
    rw [map_zero] at ne
    filter_upwards [hy, (a.lim _).eventually (Units.isOpen.mem_nhds (ne.isUnit.map k))]
      with t hy hu q hz
    exact lift_relations hn hp hm hu hy q hz

variable [CharZero K] [CompleteSpace A]

private lemma Arc.reach (hε : Continuous ε) {z : K} (hz : Transcendental ℤ z)
    {γ : K → A} (tγ : Tendsto γ (𝓝 0) (𝓝 (algebraMap K A z)))
    (hγ : ∀ᶠ t in 𝓝 0, ε (γ t) = z) (s : Finset K) :
    ∃ (B : Subring K) (b : B) (g : K → B →+* A),
      Arc ε B.subtype g ∧ (b : K) = z ∧ (∀ᶠ t in 𝓝 0, g t b = γ t) ∧
        ∀ x ∈ s, x ∈ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let i := algebraMap ℤ K
    have a : Arc ε i (fun _ => (algebraMap K A).comp i) :=
      ⟨fun _ => tendsto_const_nhds, Eventually.of_forall fun _ => Subsingleton.elim _ _⟩
    let j := eval₂RingHom i z
    obtain ⟨g, arc, hg⟩ := (a.poly tγ hγ).lift (Eventually.of_forall fun t q hq => by
      rw [show q = 0 from not_not.mp fun hne => hz ⟨q, hne, hq⟩]
      exact Ideal.zero_mem _)
    refine ⟨_, j.rangeRestrict X, g, arc, eval₂_X i z, hg.mono fun t h => ?_, by simp⟩
    exact (RingHom.congr_fun h X).trans (eval₂_X _ _)
  | @insert x s _ ih =>
    obtain ⟨B, b, g, a, hb, hg, hs⟩ := ih
    let j := eval₂RingHom B.subtype x
    obtain ⟨y, a', h⟩ := a.poly_extend Subtype.val_injective hε x
    obtain ⟨u, arc, hu⟩ := a'.lift h
    refine ⟨_, j.rangeRestrict (C b), u, arc, (eval₂_C B.subtype x).trans hb, ?_, ?_⟩
    · filter_upwards [hu, hg] with t ht hg
      exact (RingHom.congr_fun ht (C b)).trans ((eval₂_C _ _).trans hg)
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨X, eval₂_X _ _⟩
      · exact ⟨C ⟨t, hs t ht⟩, eval₂_C _ _⟩

/-- Move one transcendental coordinate linearly. -/
public theorem deform (hε : Continuous ε) {X : A} (hX : ε X = 0)
    [Algebra.FiniteType ℤ S] {x : S →+* K} {z : S} (hz : Transcendental ℤ (x z)) :
    ∃ (d : K) (g : S →+* A), d ≠ 0 ∧
      ε.toRingHom.comp g = x ∧ RingHom.ker x ≤ RingHom.ker g ∧
      g z = algebraMap K A (x z) + d • X := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := S)
  let γ d := algebraMap K A (x z) + (d : K) • X
  have t : Tendsto γ (𝓝 0) (𝓝 (algebraMap K A (x z))) := by
    simpa using (tendsto_const_nhds (x := algebraMap K A (x z))).add
      ((tendsto_id (α := K) (x := 𝓝 0)).smul (tendsto_const_nhds (x := X)))
  obtain ⟨B, b, gs, a, hb, hg, h⟩ := Arc.reach hε hz t
    (Eventually.of_forall fun d => by simp [γ, hX]) (s.image x)
  have h' (r : S) : x r ∈ B := by
    have hr : r ∈ Algebra.adjoin ℤ (s : Set S) := hs.symm ▸ Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem r hr => exact h _ (Finset.mem_image_of_mem _ hr)
    | algebraMap => simp
    | add _ _ _ _ h k => rw [map_add]; exact B.add_mem h k
    | mul _ _ _ _ h k => rw [map_mul]; exact B.mul_mem h k
  let j := x.codRestrict B h'
  obtain ⟨d, hd, aug, e⟩ := (eventually_mem_nhdsWithin.and
    ((a.aug.and hg).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ)))).exists
  refine ⟨d, (gs d).comp j, hd, ?_, ?_, ?_⟩
  · exact RingHom.ext fun r => RingHom.congr_fun aug (j r)
  · intro r hr
    rw [RingHom.mem_ker, RingHom.comp_apply, show j r = 0 from Subtype.ext hr, map_zero]
  · rw [RingHom.comp_apply, show j z = b from Subtype.ext hb.symm]
    exact e

end OAI.NumberTheory.Langlands.WeightMonodromy.Varieties

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Varieties

/-! ### Algebraicization criterion -/

variable {K : Type} {R : Type} [CommRing R] [Algebra.FiniteType ℤ R]

private lemma factors [Field K] [CharZero K] (x : R →+* K)
    (hx : ∀ z, IsAlgebraic ℤ (x z)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (i : F →+* K) (f : R →+* F),
      i.comp f = x := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  let E := IntermediateField.adjoin ℚ (s.image x : Set K)
  have : FiniteDimensional ℚ E := by
    apply IntermediateField.finiteDimensional_adjoin
    intro a ha
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
    exact ((hx z).extendScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)).isIntegral
  refine ⟨E, _, NumberField.mk, E.val.toRingHom, x.codRestrict E ?_, rfl⟩
  intro z
  have h : z ∈ Algebra.adjoin ℤ (s : Set R) := hs.symm ▸ Algebra.mem_top
  induction h using Algebra.adjoin_induction with
  | mem _ hz =>
    exact IntermediateField.subset_adjoin ℚ _ (Finset.mem_image_of_mem x hz)
  | algebraMap => simp
  | add _ _ _ _ h k => rw [map_add]; exact E.add_mem h k
  | mul _ _ _ _ h k => rw [map_mul]; exact E.mul_mem h k

omit [Algebra.FiniteType ℤ R] in
private lemma kernel_lt [Field K] {x y : R →+* K} {z : R}
    (h : RingHom.ker x ≤ RingHom.ker y) (hx : Transcendental ℤ (x z))
    (hy : IsAlgebraic ℤ (y z)) :
    RingHom.ker x < RingHom.ker y := by
  obtain ⟨p, hp, e⟩ := hy
  refine lt_of_le_not_ge h fun h' => hx ⟨p, hp, ?_⟩
  rw [← x.toIntAlgHom_apply, aeval_algHom_apply]
  rw [← y.toIntAlgHom_apply, aeval_algHom_apply] at e
  exact @h' _ e

variable [NontriviallyNormedField K] [CharZero K] {A : Type}
    [NormedCommRing A] [NormedAlgebra K A] [CompleteSpace A]

/-- A property holding in number fields and propagating along sufficiently
short arcs holds at every point. Here intended `A = K⟨T⟩`, `e t`
evaluation at `t` (near 0). -/
public theorem algebraicize
    (hd : Dense {z : K | IsAlgebraic ℚ z})
    {e : K → A →ₐ[K] K} (he : Continuous (e 0))
    {X : A} (hX : ∀ᶠ t in 𝓝 0, e t X = t)
    (P : (R →+* K) → Prop)
    (glob : ∀ (F : Type) [Field F] [NumberField F] (i : F →+* K) (f : R →+* F), P (i.comp f))
    (near : ∀ g : R →+* A, ∀ᶠ t in 𝓝 0,
      P ((e t).toRingHom.comp g) → P ((e 0).toRingHom.comp g))
    (x : R →+* K) : P x := by
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  have wf : WellFounded (fun y x : R →+* K => RingHom.ker y > RingHom.ker x) :=
    wellFounded_gt.onFun
  induction x using wf.induction with
  | h x ih =>
    by_cases! hx : ∀ z, IsAlgebraic ℤ (x z)
    · obtain ⟨F, _, _, i, f, rfl⟩ := factors x hx
      exact glob F i f
    obtain ⟨z, hz⟩ := hx
    obtain ⟨d, g, hd', hg, hk, motion⟩ := deform he hX.self_of_nhds hz
    have close : Tendsto (fun z' => (z' - x z) / d) (𝓝 (x z)) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (x z))).sub_const (x z) |>.div_const d
    obtain ⟨a, ha, ha', ha''⟩ := ((mem_closure_iff_frequently.mp (hd (x z))).and_eventually
      (close.eventually ((near g).and hX))).exists
    rw [← hg]
    apply ha'
    apply ih _ (kernel_lt ?_ hz ?_)
    · intro r hr
      rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp (hk hr), map_zero]
    · change IsAlgebraic ℤ (e _ (g z))
      rw [motion,
        map_add, AlgHom.commutes, map_smul, ha'', smul_eq_mul, mul_div_cancel₀ _ hd']
      simpa using ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (show IsAlgebraic ℚ a from ha))

end OAI.NumberTheory.Langlands.WeightMonodromy.Varieties
