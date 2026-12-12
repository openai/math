module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.Transcendence.AffineSol
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import all OAI.NumberTheory.Transcendence.Geo.An.SolDense
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Localization.Cardinality

/-!
# Algebraization by specialization

On a regular affine of finite type, an assignment of scalars natural for field-valued
points is regular if it is continuous on a suitable slice of the complex points.
To make generic points dense even for large coefficient fields, we first embed ℂ
in itself with ample relative transcendence degree and then use Noether normalization.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison
open Set Filter _root_.Topology Function

variable {k A : Type} [Field k] [CommRing A]

def DenseGenericPoints (σ : k →+* ℂ) (A : Type) [CommRing A] [Algebra k A] : Prop :=
  Dense {x : Sol σ A | Injective x}

/-- Generic points are dense in every affine space for this embedding. -/
public def Wide (σ : k →+* ℂ) : Prop :=
  ∀ n, DenseGenericPoints σ (MvPolynomial (Fin n) k)

/-! Dense generics in polynomial spaces can be arranged using a
single embedding. Compress, use the independent variables, then
translate them by arbitrary constants. -/

section Compress
open MvPolynomial

open Cardinal in
lemma compress (K : Type) [Field K] [Algebra K ℂ] [Countable K] :
    ∃ g : MvPolynomial ℕ ℂ →ₐ[K] ℂ, Injective g := by
  let L := FractionRing (MvPolynomial ℕ ℂ)
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have h : #ℂ = Algebra.trdeg K ℂ := by
    obtain ⟨_, h⟩ := exists_isTranscendenceBasis K ℂ
    rw [← h.cardinalMk_eq_trdeg]
    exact IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ h mk_le_aleph0 aleph0_lt_mk
  have small : Algebra.trdeg K L ≤ #ℂ := by
    obtain ⟨_, e⟩ := exists_isTranscendenceBasis K L
    rw [← e.cardinalMk_eq_trdeg]
    refine (mk_subtype_le _).trans ?_
    rw [mk_fractionRing, cardinalMk_eq_max]
    exact max_le (max_le le_rfl (mk_le_aleph0.trans aleph0_lt_mk.le)) aleph0_lt_mk.le
  obtain ⟨g⟩ := Fields.algHom_trdeg (lift_le.mpr (small.trans h.le))
  exact ⟨g.comp (IsScalarTower.toAlgHom ..), g.injective.comp
    (IsFractionRing.injective (MvPolynomial ℕ ℂ) L)⟩

lemma shifted_wide (g : MvPolynomial ℕ ℂ →+* ℂ) (hg : Injective g) (τ : k →+* ℂ) :
    Wide ((g.comp C).comp τ) := by
  intro n
  let v (i : Fin n) (a : ℂ) := g (X i.val) + g (C a)
  have hd (i : Fin n) : DenseRange (v i) :=
    let e := Homeomorph.addLeft (g (X i.val))
    e.surjective.denseRange.comp (Sol.dense_embedding_complex (g.comp C)) e.continuous
  refine Dense.mono ?_ ((Sol.surj_solOf _).denseRange.dense_image (Sol.continuous_solOf _)
    (DenseRange.piMap hd))
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  let f := eval₂Hom (C.comp τ) fun i => X i.val + C (a i)
  let u : MvPolynomial ℕ ℂ →+* MvPolynomial (Fin n) ℂ :=
    eval₂Hom C fun i => if h : i < n then X ⟨i, h⟩ - C (a ⟨i, h⟩) else 0
  have left : u.comp f = MvPolynomial.map τ := by
    ext <;> simp [u, f]
  have hf : Injective f := Injective.of_comp (f := u) (show Injective (u.comp f) by
    rw [left]; exact map_injective _ τ.injective)
  have right : eval₂Hom ((g.comp C).comp τ) (Pi.map v a) = g.comp f := by
    ext <;> simp [f, v]
  change Injective (eval₂Hom _ _)
  rw [right]
  exact hg.comp hf

public lemma exists_wide_over {K : Type} [Field K] [Countable K]
    (κ : K →+* k) (τ : k →+* ℂ) :
    ∃ σ, Wide σ ∧ σ.comp κ = τ.comp κ := by
  let := (τ.comp κ).toAlgebra
  obtain ⟨g, hg⟩ := compress K
  exact ⟨_, shifted_wide g.toRingHom hg τ, RingHom.ext g.commutes⟩

public lemma exists_wide (τ : k →+* ℂ) : ∃ σ : k →+* ℂ, Wide σ := by
  have : CharZero k := by let := τ.toAlgebra; exact CharZero.of_module ℂ
  obtain ⟨_, h, _⟩ := exists_wide_over (algebraMap ℚ k) τ
  exact ⟨_, h⟩

end Compress

variable {σ : k →+* ℂ}

/-! Propagate from polynomial spaces via Galois closure. The middle
cover has open projection by the orbit-fiber criterion, and injectivity
ascends there by integrality. Thus we get points of every support,
including generalizations arbitrarily nearby. -/

section Density
variable [Algebra k A]
open Sol

lemma DenseGenericPoints.ascend {R : Type} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra R A] [IsScalarTower k R A] (h : DenseGenericPoints σ R)
    (hc : HasInvariantCover R A) : DenseGenericPoints σ A := by
  obtain ⟨B, _, _, i, _, hint, hinj, _, _, hi, hi'⟩ := hc
  let := Algebra.compHom B (algebraMap k R)
  have : IsScalarTower k R B := .of_algebraMap_eq (fun _ => rfl)
  have hq : IsQuotientMap (Orbit.res R (σ := σ) (A := B)) :=
    (proper_comp σ (IsScalarTower.toAlgHom k R B) hint.1).isClosedMap.isQuotientMap
      (continuous_comp _) (surj_comp_integral σ (IsScalarTower.toAlgHom k R B) hint.1 hinj)
  refine Dense.mono ?_
    ((surj_comp_integral σ (i.restrictScalars k) hi' hi).denseRange.dense_image
      (continuous_comp _) (Dense.preimage h (Orbit.open_res hq)))
  rintro _ ⟨x, hx, rfl⟩
  let := x.toRingHom.toAlgebra
  let := Algebra.compHom ℂ (algebraMap R B)
  have : IsScalarTower R B ℂ := .of_algebraMap_eq (fun _ => rfl)
  exact (Algebra.IsAlgebraic.injective_tower_top (R := R) (A := ℂ) B hx).comp hi

variable [Algebra.FiniteType k A]

lemma Wide.generic [IsDomain A] (h : Wide σ) :
    DenseGenericPoints σ A ∧ Nonempty (Sol σ A) := by
  have : CharZero k := by let := σ.toAlgebra; exact CharZero.of_module ℂ
  obtain ⟨n, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral R A := ⟨hi⟩
  have : IsScalarTower k R A := .of_algebraMap_eq (fun _ => (g.commutes _).symm)
  have := Algebra.FiniteType.of_restrictScalars_finiteType k R A
  obtain ⟨x, _⟩ := surj_comp_integral σ g hi hg (solOf _ 0)
  exact ⟨(h n).ascend (hasInvariantCover R A hg), ⟨x⟩⟩

public lemma Wide.often_ker (h : Wide σ) (v : Sol σ A)
    {q : Ideal A} [q.IsPrime] (le : q ≤ RingHom.ker v) :
    ∃ᶠ u in 𝓝 v, RingHom.ker u = q := by
  let := σ.toAlgebra
  let z : Sol σ (A ⧸ q) :=
    Sol.equivAlgHom.symm (Ideal.Quotient.liftₐ q (Sol.equivAlgHom v) le)
  have ez : v = z.comp (Ideal.Quotient.mkₐ k q) := Sol.ext fun _ => rfl
  rw [ez]
  refine ((continuous_comp _).tendsto z).frequently
    ((mem_closure_iff_frequently.mp (h.generic.1 z)).mono fun y hy => ?_)
  exact Ideal.ext fun _ => (map_eq_zero_iff y hy).trans Ideal.Quotient.eq_zero_iff_mem

public lemma Wide.exists_ker (h : Wide σ) (q : Ideal A) [q.IsPrime] :
    ∃ u : Sol σ A, RingHom.ker u = q := by
  obtain ⟨z⟩ := (h.generic (A := A ⧸ q)).2
  refine (h.often_ker (z.comp (Ideal.Quotient.mkₐ k q)) (q := q) ?_).exists
  intro a ha
  change z (Ideal.Quotient.mk _ a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

end Density

attribute [local instance] RingHom.ker_isPrime
  IsRegularRing.isRegularLocalRing_localization
  IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid

abbrev localizationMap (p : Ideal A) [p.IsPrime] :=
  algebraMap A (Localization.AtPrime p)

/-- Kernel of localization, i.e. (when regular) the prime of the
irreducible component through p. -/
@[expose] public def componentIdeal (p : Ideal A) [p.IsPrime] : Ideal A :=
  RingHom.ker (algebraMap A (Localization.AtPrime p))

section Component
variable [IsRegularRing A] (p : Ideal A) [p.IsPrime]

omit [IsRegularRing A] in
lemma isUnit_localizationMap (a : A) :
    IsUnit (localizationMap p a) ↔ a ∉ p :=
  IsLocalization.AtPrime.isUnit_to_map_iff _ p a

public lemma componentIdeal_prime : (componentIdeal p).IsPrime :=
  RingHom.ker_isPrime (localizationMap p)

omit [IsRegularRing A] in
public lemma componentIdeal_le : componentIdeal p ≤ p :=
  fun a ha => not_not.mp fun hn => ((isUnit_localizationMap p a).mpr hn).ne_zero ha

lemma componentIdeal_around [Algebra k A] (σ : k →+* ℂ) :
    ∃ c ∉ p, ∀ w : Sol σ A, w c ≠ 0 → componentIdeal p ≤ RingHom.ker w := by
  obtain ⟨s, es⟩ := IsNoetherian.noetherian (componentIdeal p)
  choose c hc using fun a : s => (IsLocalization.map_eq_zero_iff
    p.primeCompl _ a.val).mp
    (show a.val ∈ componentIdeal p from es ▸ Submodule.subset_span a.property)
  refine ⟨∏ a, (c a).val, p.primeCompl.prod_mem (fun _ _ => (c _).property), ?_⟩
  intro w hw
  rw [map_prod, Finset.prod_ne_zero_iff] at hw
  rw [← es, Submodule.span_le]
  intro a ha
  exact (mul_eq_zero.mp (show w (c ⟨a, ha⟩).val * w a = 0 from
    by rw [← map_mul, hc ⟨a, ha⟩, map_zero])).resolve_left (hw _ (Finset.mem_univ _))

end Component

/-- Assignment of scalars natural on field-valued points. An embedding
is provided, but the assignment must not depend on its choice. -/
public structure SpecializationFamily (A : Type) [CommRing A] where
  get {K : Type} [Field K] (s : K →+* ℂ) (x : A →+* K) : K
  natural {K L : Type} [Field K] [Field L] (s : K →+* ℂ) (t : L →+* ℂ)
    {x : A →+* K} {y : A →+* L} (u : K →+* L) :
    u.comp x = y → u (get s x) = get t y

/-! On each component the generic residue field value is a fraction.
At any local ring there reduce the fraction. An irreducible dividing
the denominator would, by specialization to its generic point, have
to divide the numerator too. Thus the denominator is a unit.
Specialization uses continuity. -/

namespace SpecializationFamily
variable {K L : Type} [Field K] [Field L]
variable (d : SpecializationFamily A)

lemma lift (x : A →+* K) {p : Ideal A} [p.IsPrime] (e : p = RingHom.ker x) :
    ∃ u : p.ResidueField →+* K, u.comp (algebraMap A _) = x := by
  have h : p.primeCompl ≤ (IsUnit.submonoid K).comap x :=
    fun _ ha => isUnit_iff_ne_zero.mpr (fun hz => ha (e.ge hz))
  exact ⟨Ideal.ResidueField.lift p x e.le h,
    RingHom.ext (Ideal.ResidueField.lift_algebraMap p x e.le h)⟩

lemma change_iff (s : K →+* ℂ) (t : L →+* ℂ)
    {x : A →+* K} {y : A →+* L} (u : K →+* L) (e : u.comp x = y)
    {a b : A} :
    x a = d.get s x * x b ↔ y a = d.get t y * y b := by
  rw [← u.injective.eq_iff, map_mul, d.natural s t u e, ← e]
  rfl

lemma transfer (s : K →+* ℂ) (t : L →+* ℂ)
    (x : A →+* K) (y : A →+* L)
    (e : RingHom.ker x = RingHom.ker y)
    {a b : A} :
    x a = d.get s x * x b → y a = d.get t y * y b := by
  obtain ⟨u, eu⟩ := lift x rfl
  obtain ⟨v, ev⟩ := lift y e
  exact ((d.change_iff (s.comp u) s u eu).symm.trans (d.change_iff _ t v ev)).mp

lemma denom (s : K →+* ℂ) (x : A →+* K) :
    ∃ a b, x b ≠ 0 ∧ x a = d.get s x * x b := by
  let p := RingHom.ker x
  obtain ⟨u, e⟩ := lift x rfl
  obtain ⟨⟨a, b, hb⟩, he⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ p))
    (d.get (s.comp u) (algebraMap A _))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨a, b, fun h => nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.mpr h),
    (d.change_iff _ s u e).mp he.symm⟩

variable [Algebra k A]

@[expose] public def fn (u : Sol σ A) : ℂ := d.get (.id ℂ) u.toRingHom

lemma reduced [IsRegularRing A] (p : Ideal A) [p.IsPrime]
    (u : Sol σ A) (eh : RingHom.ker u = componentIdeal p) :
    ∃ a b, u a = d.fn u * u b ∧
      IsRelPrime (localizationMap p a) (localizationMap p b) ∧ localizationMap p b ≠ 0 := by
  obtain ⟨a, b, hb, ha⟩ := d.denom (.id ℂ) u.toRingHom
  change u a = d.fn u * u b at ha
  have hb' : localizationMap p b ≠ 0 := fun h => hb (eh.ge h)
  obtain ⟨α, β, c, rp, eα, eβ⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' (localizationMap p a) _ hb'
  obtain ⟨x, y, t, hx, hy⟩ := IsLocalization.surj₂ p.primeCompl _ α β
  have unit := (isUnit_localizationMap p _).mpr t.property
  refine ⟨x, y, ?_, ?_, ?_⟩
  · have z : x * b - a * y ∈ RingHom.ker u := by
      rw [eh]
      change localizationMap p _ = 0
      rw [map_sub, map_mul, map_mul, ← hx, ← hy, ← eα, ← eβ]
      ring
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero, ha, mul_right_comm (d.fn u)] at z
    exact mul_right_cancel₀ hb z
  · rw [← hx, ← hy, isRelPrime_mul_unit_right unit]
    exact rp
  · rw [← hy]
    rw [← eβ] at hb'
    exact mul_ne_zero (right_ne_zero_of_mul hb') unit.ne_zero

variable [Algebra.FiniteType k A]
variable (wide : Wide σ) (hc : Continuous (d.fn (σ := σ)))
include wide hc

lemma specialize (u v : Sol σ A) (le : RingHom.ker u ≤ RingHom.ker v)
    {a b : A} (e : u a = d.fn u * u b) :
    v a = d.fn v * v b :=
  tendsto_nhds_unique_of_frequently_eq ((Sol.continuous_apply a).tendsto v)
    ((hc.tendsto v).mul ((Sol.continuous_apply b).tendsto v))
    ((wide.often_ker v le).mono (fun w ew =>
      d.transfer (.id ℂ) (.id ℂ) u.toRingHom w.toRingHom ew.symm e))

variable [IsRegularRing A]

lemma on_component (p : Ideal A) [p.IsPrime] :
    ∃ a b, b ∉ p ∧ ∀ w : Sol σ A, componentIdeal p ≤ RingHom.ker w →
      w a = d.fn w * w b := by
  have := componentIdeal_prime p
  obtain ⟨u, eu⟩ := wide.exists_ker (componentIdeal p)
  obtain ⟨a, b, e, rp, nz⟩ := d.reduced p u eu
  refine ⟨a, b, (isUnit_localizationMap p _).mp ?_,
    fun w le => d.specialize wide hc u w (eu.le.trans le) e⟩
  by_contra h
  obtain ⟨π, irr, dv⟩ := WfDvdMonoid.exists_irreducible_factor h nz
  have := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  let q := Ideal.comap (localizationMap p) (Ideal.span {π})
  have mem (r) : r ∈ q ↔ π ∣ localizationMap p r := Ideal.mem_span_singleton
  obtain ⟨w, ew⟩ := wide.exists_ker q
  have le : RingHom.ker u ≤ RingHom.ker w := by
    rw [eu, ew]
    intro r hr
    rw [mem, show localizationMap p r = 0 from hr]
    exact dvd_zero _
  apply irr.not_isUnit
  refine rp ((mem a).mp ?_) dv
  rw [← ew, RingHom.mem_ker, d.specialize wide hc u w le e]
  rw [show w b = 0 from ew.ge ((mem b).mpr dv), mul_zero]

lemma global :
    ∃ a, ∀ w : Sol σ A, w a = d.fn w := by
  let I : Ideal A := {
    carrier := {b | ∃ a, ∀ w : Sol σ A, w a = d.fn w * w b}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a, h⟩ ⟨b, g⟩
      exact ⟨a+b, fun w => by rw [map_add, map_add, h, g, mul_add]⟩
    smul_mem' := by
      rintro r _ ⟨a, h⟩
      exact ⟨r*a, fun w => by rw [smul_eq_mul, map_mul, map_mul, h, mul_left_comm]⟩
  }
  suffices I = ⊤ by
    obtain ⟨a, h⟩ : (1 : A) ∈ I := this.symm ▸ Submodule.mem_top
    exact ⟨a, fun w => by rw [h, map_one, mul_one]⟩
  by_contra hn
  obtain ⟨p, hp, i⟩ := Ideal.exists_le_maximal I hn
  obtain ⟨a, b, hb, e⟩ := d.on_component wide hc p
  obtain ⟨c, hc', cut⟩ := componentIdeal_around p σ
  have ne : b*c ∉ p := p.primeCompl.mul_mem hb hc'
  refine ne (i ⟨a*c, fun w => ?_⟩)
  rw [map_mul, map_mul, ← mul_assoc]
  by_cases h : w c = 0
  · rw [h, mul_zero, mul_zero]
  · rw [e w (cut w h)]

public theorem regular :
    ∃ a, ∀ {K : Type} [Field K] (s : K →+* ℂ) (x : A →+* K), d.get s x = x a := by
  obtain ⟨a, ha⟩ := d.global wide hc
  refine ⟨a, fun s x => ?_⟩
  obtain ⟨w, e⟩ := wide.exists_ker (RingHom.ker x)
  have hw : w a = d.fn w * w 1 := by rw [ha, map_one, mul_one]
  rw [d.transfer (.id ℂ) s w.toRingHom x e hw, map_one, mul_one]

end SpecializationFamily
end OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison
