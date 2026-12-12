module

public import OAI.NumberTheory.Transcendence.PeriodSystems.FrameGluing
public import OAI.NumberTheory.Transcendence.PeriodSystems.AffineCharts
public import OAI.NumberTheory.Transcendence.Geo.An.SolDense
import OAI.NumberTheory.Transcendence.Geo.An.Affine
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Fields.CountableImages
import OAI.NumberTheory.Transcendence.Geo.RET.Removal
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Algebraicity of Galois-equivariant functions on an affine probe

A continuous equivariant function on a lifted open of a smooth affine probe
is locally a fraction. Continuity along prime specializations clears the
possible poles, and a finite principal cover glues the local expressions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems.AffineProbe

open Set Filter Topology

variable {W : MarkedBase} {K : IntermediateField ℚ ℂ} (P : AffineProbe W K)

open AlgebraicGeometry

local instance locallyOfFiniteType_structureMap {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A] :
    LocallyOfFiniteType (Sp.map (algebraMap K A)) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

lemma locallyCompactSpace_solutions {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A] :
    LocallyCompactSpace (Sol (algebraMap K ℂ) A) := by
  obtain ⟨n, _, i, w, hi⟩ := exists_isClosedImmersion_affineSpace
    (Sp.map (algebraMap K A))
  exact (((AffineSpace.anHomeomorph n _).isClosedEmbedding.comp
    (i.isClosedEmbedding_an w)).comp (Sol.ptHomeo _ _).isClosedEmbedding).locallyCompactSpace

public lemma countable_coordinateRing : Countable P.A := by
  have : Countable qbar := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar).trans (by simp))
  have : Countable K := (fieldInclusion P.field_le_qbar).injective.countable
  exact Sp.countable_ring (Sp.map (algebraMap K P.A))

lemma frequently_injective {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [IsDomain A] [Countable A] (x : Sol (algebraMap K ℂ) A) :
    ∃ᶠ y in 𝓝 x, ∀ a, y a = 0 ↔ a = 0 := by
  have : LocallyCompactSpace (Sol (algebraMap K ℂ) A) := locallyCompactSpace_solutions
  let S (a : {a : A // a ≠ 0}) := {y : Sol (algebraMap K ℂ) A | y a.val ≠ 0}
  have h : Dense (⋂ a, S a) :=
    dense_iInter_of_isOpen (fun _ => isOpen_ne_fun (Sol.continuous_apply _) continuous_const)
      (fun a => Sol.dense_nonvanishing _ a.property)
  refine (mem_closure_iff_frequently.mp (h x)).mono fun y hy a => ⟨?_, by rintro rfl; exact map_zero y⟩
  exact not_imp_not.mp fun hn => mem_iInter.mp hy ⟨a, hn⟩

/-- Any generalization of v's support occurs arbitrarily close to v. -/
public lemma frequently_eval_ker_eq_of_le (v : P.LiftedPoint) {q : Ideal P.A} [q.IsPrime]
    (le : q ≤ RingHom.ker (P.eval v)) :
    ∃ᶠ u in 𝓝 v, RingHom.ker (P.eval u) = q := by
  have := P.countable_coordinateRing
  have : Countable (P.A ⧸ q) := Ideal.Quotient.mk_surjective.countable
  suffices h : ∃ᶠ x in 𝓝 (P.point v), RingHom.ker x.toRingHom = q from
    frequently_map.mp (h.filter_mono (P.isLocalHomeomorph_point.isOpenMap.nhds_le v))
  let z := Sol.equivAlgHom.symm (Ideal.Quotient.liftₐ q (P.eval v) le)
  have ez : P.point v = z.comp (Ideal.Quotient.mkₐ K q) := Sol.ext fun _ => rfl
  rw [ez]
  refine ((Sol.continuous_comp _).tendsto z).frequently ((frequently_injective z).mono fun y hy => ?_)
  exact Ideal.ext fun a => (hy _).trans Ideal.Quotient.eq_zero_iff_mem

public lemma exists_aut_of_eval_ker_eq (v u : P.LiftedPoint) (h : RingHom.ker (P.eval v) = RingHom.ker (P.eval u)) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a, σ (P.eval v a) = P.eval u a := by
  have := P.countable_coordinateRing
  exact Fields.conjugate_of_countable (P.eval v).toRingHom (P.eval u).toRingHom (countable_range _)
    (fun a => show a ∈ RingHom.ker (P.eval v) ↔ a ∈ RingHom.ker (P.eval u) from h ▸ Iff.rfl)

/-- A continuous equivariant function on an open set. -/
public structure IsEquivariantOn (s : Set P.LiftedPoint) (f : P.LiftedPoint → ℂ) : Prop where
  open' : IsOpen s
  continuous : ContinuousOn f s
  gal : ∀ u ∈ s, ∀ v ∈ s, ∀ σ : ℂ ≃+* ℂ, (∀ a, σ (P.eval u a) = P.eval v a) → σ (f u) = f v

attribute [local instance] RingHom.ker_isPrime

namespace IsEquivariantOn

variable {P} {s : Set P.LiftedPoint} {f : P.LiftedPoint → ℂ} (hf : P.IsEquivariantOn s f) {u v : P.LiftedPoint}
include hf

lemma exists_fraction_at_point (hu : u ∈ s) :
    ∃ a b, P.eval u b ≠ 0 ∧ P.eval u a = f u * P.eval u b := by
  let L := IntermediateField.adjoin K ((P.eval u).range : Set ℂ)
  have h : f u ∈ L := by
    rw [← Fields.fixed_iff_mem]
    exact fun σ => hf.gal _ hu _ hu σ.toRingEquiv fun a =>
      σ.commutes ⟨_, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩
  unfold L at h
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq] at h
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, e⟩ := h
  by_cases hb : P.eval u b = 0
  · exact ⟨0, 1, by simp [e, hb]⟩
  · exact ⟨a, b, hb, ((eq_div_iff hb).mp e).symm⟩

lemma eq_of_generalization (hu : u ∈ s) (hv : v ∈ s) (h : RingHom.ker (P.eval u) ≤ RingHom.ker (P.eval v))
    {a b} (e : P.eval u a = f u * P.eval u b) : P.eval v a = f v * P.eval v b := by
  have m := hf.open'.mem_nhds hv
  refine tendsto_nhds_unique_of_frequently_eq ((P.continuous_eval a).tendsto v)
    ((hf.continuous.continuousAt m).tendsto.mul ((P.continuous_eval b).tendsto v)) ?_
  refine ((P.frequently_eval_ker_eq_of_le v h).and_eventually m).mono ?_
  rintro w ⟨ew, hw⟩
  obtain ⟨σ, hσ⟩ := P.exists_aut_of_eval_ker_eq _ _ ew.symm
  rw [← hf.gal _ hu _ hw σ hσ, ← hσ, ← hσ, e, map_mul]

end IsEquivariantOn

attribute [local instance] IsRegularRing.isRegularLocalRing_localization
  IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid

/-- Localization of the coordinate ring at the support of a lifted point. -/
abbrev localizationAtPoint (v : P.LiftedPoint) :=
  algebraMap P.A (Localization.AtPrime (RingHom.ker (P.eval v)))

local instance : IsRegularRing P.A := IsRegularRing.of_smooth K P.A

/-- Kernel of localization at v's support, i.e., the prime ideal of the irreducible
component through v. -/
public def componentIdeal (v : P.LiftedPoint) : Ideal P.A :=
  RingHom.ker (P.localizationAtPoint v)

public instance componentIdeal_isPrime (v : P.LiftedPoint) : (P.componentIdeal v).IsPrime :=
  RingHom.ker_isPrime _

lemma isUnit_localizationAtPoint_iff (v : P.LiftedPoint) (a : P.A) :
    IsUnit (P.localizationAtPoint v a) ↔ P.eval v a ≠ 0 :=
  IsLocalization.AtPrime.isUnit_to_map_iff _ (RingHom.ker (P.eval v)) a

public lemma componentIdeal_le_eval_ker (v : P.LiftedPoint) : P.componentIdeal v ≤ RingHom.ker (P.eval v) :=
  fun a ha => not_not.mp fun hn => ((P.isUnit_localizationAtPoint_iff v a).mpr hn).ne_zero ha

/-- A principal neighborhood on the same component. -/
public lemma exists_principal_open_le_eval_ker (v : P.LiftedPoint) :
    ∃ c, P.eval v c ≠ 0 ∧ ∀ w, P.eval w c ≠ 0 → P.componentIdeal v ≤ RingHom.ker (P.eval w) := by
  obtain ⟨s, es⟩ := IsNoetherian.noetherian (P.componentIdeal v)
  choose c hc using fun a : s => (IsLocalization.map_eq_zero_iff
    (RingHom.ker (P.eval v)).primeCompl _ a.val).mp
    (show a.val ∈ P.componentIdeal v from es ▸ Submodule.subset_span a.property)
  refine ⟨∏ a, (c a).val, ?_, ?_⟩
  · rw [map_prod, Finset.prod_ne_zero_iff]
    exact fun a _ => (c a).property
  intro w hw
  rw [map_prod, Finset.prod_ne_zero_iff] at hw
  rw [← es, Submodule.span_le]
  intro a ha
  exact (mul_eq_zero.mp (show P.eval w (c ⟨a,ha⟩).val * P.eval w a = 0 from
    by rw [← map_mul, hc ⟨a,ha⟩, map_zero])).resolve_left (hw _ (Finset.mem_univ _))

namespace IsEquivariantOn

variable {P} {s : Set P.LiftedPoint} {f : P.LiftedPoint → ℂ} (hf : P.IsEquivariantOn s f) {u v : P.LiftedPoint}
include hf

lemma exists_reduced_fraction (hu : u ∈ s) (eh : RingHom.ker (P.eval u) = P.componentIdeal v) :
    ∃ a b, P.eval u a = f u * P.eval u b ∧
      IsRelPrime (P.localizationAtPoint v a) (P.localizationAtPoint v b) ∧ P.localizationAtPoint v b ≠ 0 := by
  obtain ⟨a, b, hb, ha⟩ := hf.exists_fraction_at_point hu
  have hb' : P.localizationAtPoint v b ≠ 0 :=
    fun h => hb (show b ∈ RingHom.ker (P.eval u) by rw [eh]; exact h)
  obtain ⟨α, β, d, rp, eα, eβ⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' (P.localizationAtPoint v a) _ hb'
  obtain ⟨A, B, t, hA, hB⟩ :=
    IsLocalization.surj₂ (RingHom.ker (P.eval v)).primeCompl _ α β
  have unit := (P.isUnit_localizationAtPoint_iff v _).mpr t.property
  refine ⟨A, B, ?_, ?_, ?_⟩
  · have z : A * b - a * B ∈ RingHom.ker (P.eval u) := by
      rw [eh]
      change P.localizationAtPoint v _ = 0
      rw [map_sub, map_mul, map_mul, ← hA, ← hB, ← eα, ← eβ]
      ring
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero, ha,
        mul_right_comm (f u)] at z
    exact mul_right_cancel₀ hb z
  · rw [← hA, ← hB, isRelPrime_mul_unit_right unit]
    exact rp
  · rw [← hB]
    rw [← eβ] at hb'
    exact mul_ne_zero (right_ne_zero_of_mul hb') unit.ne_zero

lemma exists_fraction_on_component (hv : v ∈ s) :
    ∃ a b, P.eval v b ≠ 0 ∧ ∀ w ∈ s, P.componentIdeal v ≤ RingHom.ker (P.eval w) →
      P.eval w a = f w * P.eval w b := by
  have near := hf.open'.eventually_mem hv
  obtain ⟨u, eu, hu⟩ := ((P.frequently_eval_ker_eq_of_le v (P.componentIdeal_le_eval_ker v)).and_eventually near).exists
  obtain ⟨a, b, e, rp, nz⟩ := hf.exists_reduced_fraction hu eu
  refine ⟨a, b, (P.isUnit_localizationAtPoint_iff v _).mp ?_, fun w hw le =>
    hf.eq_of_generalization hu hw (eu.le.trans le) e⟩
  by_contra h
  obtain ⟨π, irr, dv⟩ := WfDvdMonoid.exists_irreducible_factor h nz
  have := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  let q := Ideal.comap (P.localizationAtPoint v) (Ideal.span {π})
  have mem (r) : r ∈ q ↔ π ∣ P.localizationAtPoint v r := Ideal.mem_span_singleton
  have le : q ≤ RingHom.ker (P.eval v) := fun r hr =>
    not_not.mp fun hn => irr.not_isUnit
      (isUnit_of_dvd_unit ((mem r).mp hr) ((P.isUnit_localizationAtPoint_iff v r).mpr hn))
  obtain ⟨w, ew, hw⟩ := ((P.frequently_eval_ker_eq_of_le v le).and_eventually near).exists
  have le' : RingHom.ker (P.eval u) ≤ RingHom.ker (P.eval w) := by
    rw [eu, ew]
    intro r hr
    rw [mem, show P.localizationAtPoint v r = 0 from hr]
    exact dvd_zero _
  apply irr.not_isUnit
  refine rp ((mem a).mp ?_) dv
  rw [← ew, RingHom.mem_ker, hf.eq_of_generalization hu hw le' e]
  rw [show P.eval w b = 0 from ew.ge ((mem b).mpr dv), mul_zero]

/-- Clearing denominators. -/
public theorem exists_fraction (hv : v ∈ s) :
    ∃ a b, P.eval v b ≠ 0 ∧ ∀ w ∈ s, P.eval w a = f w * P.eval w b := by
  obtain ⟨a, b, hb, e⟩ := hf.exists_fraction_on_component hv
  obtain ⟨c, hc, cut⟩ := P.exists_principal_open_le_eval_ker v
  refine ⟨a * c, b * c, by rw [map_mul]; exact mul_ne_zero hb hc, fun w hw => ?_⟩
  rw [map_mul, map_mul, ← mul_assoc]
  by_cases h : P.eval w c = 0
  · rw [h, mul_zero, mul_zero]
  · rw [e w hw (cut _ h)]

end IsEquivariantOn

/-- Induction for clearing denominators. -/
public lemma holds_one_of_local_cover (D : P.A → Prop) (hz : D 0)
    (add : ∀ a b, D a → D b → D (a+b))
    (mul : ∀ r a, D a → D (r*a))
    (hit : ∀ v, ∃ a, D a ∧ P.eval v a ≠ 0) :
    D 1 := by
  let I : Ideal P.A :=
    { carrier := {a | D a}
      zero_mem' := hz
      add_mem' := add _ _
      smul_mem' := fun r => mul r _ }
  have e := (P.span_eq_top_iff_exists_eval_ne_zero I).mpr hit
  rw [Ideal.span_eq] at e
  exact e.ge (Submodule.mem_top)

public theorem exists_common_denominator {ι : Type} [Fintype ι] {s : Set P.LiftedPoint} {f : ι → P.LiftedPoint → ℂ}
    (h : ∀ i, P.IsEquivariantOn s (f i)) {v} (hv : v ∈ s) :
    ∃ (b : P.A) (a : ι → P.A), P.eval v b ≠ 0 ∧ ∀ w ∈ s, ∀ i, P.eval w (a i) = f i w * P.eval w b := by
  classical
  choose a b hb e using fun i => (h i).exists_fraction hv
  refine ⟨∏ i, b i, fun i => a i * ∏ j ∈ Finset.univ.erase i, b j, ?_, fun w hw i => ?_⟩
  · rw [map_prod, Finset.prod_ne_zero_iff]
    exact fun i _ => hb i
  · rw [← Finset.mul_prod_erase _ b (Finset.mem_univ i), map_mul, map_mul, e i w hw, mul_assoc]

public theorem exists_algebraic_eq {P : AffineProbe W K} (f : P.LiftedPoint → ℂ) (cf : Continuous f)
    (gal : ∀ v u (σ : ℂ ≃+* ℂ), (∀ a, σ (P.eval v a) = P.eval u a) → σ (f v) = f u) :
    ∃ a, ∀ v, f v = P.eval v a := by
  have hf : P.IsEquivariantOn univ f :=
    ⟨isOpen_univ, cf.continuousOn, fun v _ u _ => gal v u⟩
  let D b := ∃ a, ∀ v, P.eval v a = f v * P.eval v b
  suffices D 1 by
    obtain ⟨a, e⟩ := this
    exact ⟨a, fun v => by rw [e, map_one, mul_one]⟩
  refine P.holds_one_of_local_cover D ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro b d ⟨a, e⟩ ⟨c, g⟩
    exact ⟨a+c, fun v => by rw [map_add, map_add, e, g, mul_add]⟩
  · rintro r b ⟨a, e⟩
    exact ⟨r*a, fun v => by rw [map_mul, map_mul, e, mul_left_comm]⟩
  · intro v
    obtain ⟨a, b, hb, e⟩ := hf.exists_fraction (mem_univ v)
    exact ⟨b, ⟨a, fun w => e w trivial⟩, hb⟩

end OAI.NumberTheory.Transcendence.PeriodSystems.AffineProbe
