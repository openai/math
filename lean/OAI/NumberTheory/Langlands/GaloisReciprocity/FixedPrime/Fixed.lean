module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ComparisonStatement
public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
public import OAI.NumberTheory.Langlands.LAG.SimpleEigenAPI
public import Mathlib.NumberTheory.NumberField.CMField
import all OAI.NumberTheory.Langlands.Arithmetic
import OAI.NumberTheory.Langlands.GaloisReciprocity.FixedPrime.Split
import OAI.NumberTheory.Langlands.LAG.Char
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic

/-!
# Uniform CM model field at fixed prime for tensor constituents

Lemma infinity-cm of P8. The local field argument here uses Clifford
and a splitting neighborhood instead of pinning.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.FixedPrime

open Analysis.Langlands ArithmeticGeometry.Langlands

open _root_.NumberField FRep WeightMonodromy _root_.Filter Topology

/-- Lemma infinity-cm. -/
@[expose] def Statement [PeriodRings] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {I : Type} [Finite I] (A : I → FRep (QpBar p) (AbsGal F)),
    (∀ i, (A i).Geometric) → (∀ i, (A i).Semisimple) →
      ∃ (E : Type) (_ : Field E) (_ : NumberField E) (v : FinPlace E)
        (τ : v.Comp →+* QpBar p), IsGalois ℚ E ∧ IsCMField E ∧
        (∃ x : E, x ^ 2 = 2) ∧ Isometry τ ∧
        ∀ Y, (pi A).withTate.TensorGenerated Y →
          (∀ w, Y.Good w → ∀ n,
            (∃ x : E, τ (algebraMap E _ x) = (Y.charpoly w.aFrob).coeff n) ∧
            (∃ x : E, τ (algebraMap E _ x) = (Y.charpoly w.gFrob).coeff n)) ∧
          ∃ M : FRep v.Comp (AbsGal F), M.IsContinuous ∧ (M.map τ).Iso Y

section Dense

-- On the coeff-unique subgroup, every simple factor has a simple
-- eigenvalue somewhere. The good locus meets the splitting open,
-- since its complement is Zariski-closed.

open LAG

private theorem funcs {k G : Type} [Field k] [Group G] (X : FRep k G) :
    coord k (Module.End k X) ≤ X.coeffAlgebra.comap (precomp k X.ρ) := by
  rw [← LinearCoord.adjoin_eq, Algebra.adjoin_le_iff]
  rintro _ ⟨f, rfl⟩
  change (fun g => f (X.ρ g)) ∈ X.coeffAlgebra
  let b := Module.Free.chooseBasis k X
  have e : (fun g => f (X.ρ g)) =
      ∑ i, (fun g => f (LinearMap.smulRightₗ (b.coord i) (X.ρ g (b i)))) := by
    funext g
    rw [Finset.sum_apply, ← map_sum]
    apply congrArg f
    ext x
    rw [LinearMap.sum_apply]
    conv_lhs => rw [← b.sum_repr x, map_sum]; arg 2; ext; rw [map_smul]
    rfl
  rw [e]
  exact sum_mem fun i _ =>
    X.coeff_mem (b i) (f.comp (LinearMap.smulRightₗ (b.coord i)))

private theorem root_exists {k G K : Type} [NormedField k] [CharZero k] [IsAlgClosed k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field K] [Algebra K k]
    [SimpleEigenAPI]
    {X : FRep k G} (c : X.IsContinuous) (s : X.Simple) (uni : X.CoeffUnique Set.univ)
    {g : G} (sp : ∀ᶠ h in 𝓝 g, Splits K X h) :
    ∃ (h : G) (a : K), (X.charpoly h).rootMultiplicity (algebraMap K k a) = 1 := by
  classical
  by_contra! bad
  obtain ⟨h, x, hx⟩ := SimpleEigenAPI.exists_simple X c (strong s uni) 1
  rw [pow_one, Class.roots_cl] at hx
  refine zClosed_no_simple k X (a := X.ρ h) ?_ ⟨x, hx⟩
  intro f hf z
  apply uni (f := f ∘ X.ρ) (funcs X hf) (x := g) _ (Set.mem_univ _)
  filter_upwards [sp] with u hu
  apply z
  rintro ⟨y, hy⟩
  change (X.roots u).count y = 1 at hy
  obtain ⟨a, rfl⟩ := hu y (Multiset.count_pos.mp (hy ▸ Nat.one_pos))
  apply bad u a
  rw [← Polynomial.count_roots]
  exact hy

end Dense


variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y : FRep (QpBar p) (AbsGal F)}
  {j : AlgClosure ℚ →+* QpBar p} {E : IntermediateField ℚ (AlgClosure ℚ)}
  [PeriodRings] [LocalWDData]

-- Global control uniformly: intersect field of WD models with maximal CM.
variable (X j E) in
private def FieldOk : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] (f : ClosureHom F L) {Y},
    (X.galRes f).TensorGenerated Y → Y.Geometric ∧ Y.Semisimple ∧ Y.WDField j E

private theorem FieldOk.here (e : FieldOk X j E) (t : X.TensorGenerated Y) :
    Y.Geometric ∧ Y.Semisimple ∧ Y.WDField j E :=
  e (.id F) (by rwa [galRes_id])

private theorem event [GlobalWeightMonodromy] [ExactLocalCompatibility]
    (h : X.Geometric) (s : X.Semisimple) :
    ∀ᶠ E in cmFilter (AlgClosure ℚ), FieldOk X j E := by
  let a : TraceMember F :=
    { p := p, X := X, ok := ⟨h.isContinuous, h.finitelyRamified, s⟩, ι := j }
  obtain ⟨D, _, c⟩ := ExactLocalCompatibility.main a h
  filter_upwards [cmFilter_eventually_inf_le D] with E e L _ _ f Y t
  have lab : a.Label f Y := TensorGenerated.trans
    (tensorGenerated_prod_iff.mp (show (a.X.galRes f).withTate.TensorGenerated _ from .self)).1 t
  obtain ⟨g, ss, _⟩ := c.label c.self f lab
  have d : Y.WDField j D := WDField.of_model fun v => by
    obtain ⟨M, m, _⟩ := c.model_label c.self f lab v
    exact ⟨M, m⟩
  have r := (rootsCM (j := j) g).field
  have both {x} (a : ∃ z ∈ D, j z = x) (b : ∃ z ∈ maximalCM (AlgClosure ℚ), j z = x) :
      ∃ z ∈ E, j z = x := by
    obtain ⟨z, hz, rfl⟩ := a
    obtain ⟨y, hy, eq⟩ := b
    obtain rfl := j.injective eq
    exact ⟨_, e ⟨hz, hy⟩, rfl⟩
  exact ⟨g, ss, fun _ _ => both (d.trace ..) (r.trace ..),
    fun _ _ _ => both (d.coeff ..) (r.coeff ..)⟩

variable [LocalWDTheory] [PNT.FrobeniusDensity]
  {K : Type} [NormedField K] [CompleteSpace K] [Algebra K (QpBar p)]
  {σ : E →+* K}

private theorem trace (g : Y.Geometric) (f : Y.WDField j E)
    (a : AtEmbedding j σ (algebraMap K (QpBar p))) (x) :
    Y.char x ∈ Set.range (algebraMap K (QpBar p)) := by
  have hc := a.isometry.isClosedEmbedding.isClosed_range.preimage
    g.isContinuous.continuous_char
  have hd := PNT.FrobeniusDensity.dense_arithmetic (degreeOne_le_cofinite g.eventually_good)
  refine hc.closure_subset (closure_mono ?_ (hd x))
  rintro _ ⟨v, hv, u, rfl⟩
  obtain ⟨y, hy⟩ := f.trace_good g hv
  exact ⟨σ y, by rw [char_conj, a.extends_coeff]; exact hy.symm⟩

private theorem subgroup (e : FieldOk X j E)
    (a : AtEmbedding j σ (algebraMap K (QpBar p)))
    (H : Subgroup (AbsGal F)) (o : IsOpen (H : Set (AbsGal F))) :
    ∀ {A}, (X.comp H.subtype).TensorGenerated A →
      ∀ x, A.char x ∈ Set.range (algebraMap K (QpBar p)) := by
  obtain ⟨L, _, f, fin, eq⟩ := ClosureHom.exists_range ⟨H, o⟩
  let := f.base.toAlgebra
  have : Module.Finite F L := fin
  have := NumberField.of_module_finite F L
  change f.range = H at eq
  subst H
  intro A t x
  let b := f.galMap.toMonoidHom.rangeRestrict
  obtain ⟨y, rfl⟩ := (show Function.Surjective b from MonoidHom.rangeRestrict_surjective _) x
  rw [← char_comp]
  obtain ⟨g, _, w⟩ := e f (t.comp b)
  exact trace g w a y

-- Apply the companion-models descent criterion. On every open
-- subgroup traces of tensor constituents are already controlled;
-- on U we also have simple roots.
private theorem descend [LAG.SimpleEigenAPI] [CharZero K] [IsGalois K (QpBar p)]
    (e : FieldOk X j E) (a : AtEmbedding j σ (algebraMap K (QpBar p)))
    (U : OpenNormalSubgroup (AbsGal F)) (uni : X.CoeffUnique U)
    {g : AbsGal F} (hg : g ∈ U) (sp : ∀ᶠ u in 𝓝 g, Splits K X u)
    (unity : ∀ z, z ^ (U : Subgroup (AbsGal F)).index = 1 →
      z ∈ Set.range (algebraMap K (QpBar p)))
    (t : X.TensorGenerated Y) : Y.Descends (algebraMap K (QpBar p)) := by
  obtain ⟨geo, s, _⟩ := e.here t
  let N : Subgroup (AbsGal F) := U
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  apply descends_criterion s N unity
  · intro H le A _ h
    exact subgroup e a H
      (H.isOpen_of_mem_nhds (mem_of_superset (U.isOpen.mem_nhds U.one_mem) le))
      ((t.comp _).isSubquotient h)
  · intro A b h
    have c := (geo.isContinuous.comp N.subtype continuous_subtype_val).of_subquotient h
    have r := (t.comp N.subtype).isSubquotient h
    have v := uni.comp N.subtype U.isOpen.isOpenMap_subtype_val
    rw [show N.subtype ⁻¹' (U : Set _) = Set.univ from Set.eq_univ_of_forall fun x => x.2] at v
    apply root_exists c b (v.tensorGenerated r) (g := ⟨g, hg⟩)
    have tend : Tendsto N.subtype (𝓝 (⟨g, hg⟩ : N)) (𝓝 g) :=
      continuous_subtype_val.continuousAt
    filter_upwards [tend.eventually sp] with x hx
    exact Splits.generated (X := X.comp N.subtype) hx r

omit [PeriodRings] [LocalWDData] [LocalWDTheory] [PNT.FrobeniusDensity] in
private theorem sqrt_two :
    ∀ᶠ E : IntermediateField ℚ (AlgClosure ℚ) in cmFilter (AlgClosure ℚ),
      ∃ x : E, x ^ 2 = 2 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgClosure ℚ) (n := 2) (by decide)
  have m : x ∈ maximalCM (AlgClosure ℚ) := by
    apply mem_maximalCM_of_norm_sq (Algebra.IsAlgebraic.isAlgebraic _) 2
    intro s
    rw [← norm_pow, ← map_pow, hx, map_ofNat]
    norm_num
  filter_upwards [cmFilter_eventually_mem m] with E e
  exact ⟨⟨x, e⟩, Subtype.ext hx⟩

variable [GlobalWeightMonodromy]

-- Finitely many more numbers to include: a maximal set of distinct
-- eigenvalues for X, yielding the desired splitting neighborhood.
private theorem choose_peak (h : X.Geometric) (j : AlgClosure ℚ →+* QpBar p)
    (U : OpenNormalSubgroup (AbsGal F)) :
    ∃ g ∈ U, (∀ᶠ u in 𝓝 g, count X u ≤ count X g) ∧
      ∀ᶠ E : IntermediateField ℚ (AlgClosure ℚ) in cmFilter (AlgClosure ℚ),
        ∀ x ∈ X.roots g, ∃ z : E, j z = x := by
  obtain ⟨g, ⟨v, hv, a, ha⟩, hg, mx⟩ := peak h.isContinuous U.isOpen ⟨1, U.one_mem⟩
    (PNT.FrobeniusDensity.dense_arithmetic (degreeOne_le_cofinite h.eventually_good))
  refine ⟨g, hg, mem_of_superset (U.isOpen.mem_nhds hg) mx, ?_⟩
  apply (X.roots g).finite_toSet.eventually_all.mpr
  intro x hx
  change x ∈ X.roots g at hx
  subst g
  rw [roots_conj] at hx
  obtain ⟨z, hz, eq⟩ := (rootsCM (j := j) h).good h hv x hx
  filter_upwards [cmFilter_eventually_mem hz] with E e
  exact ⟨⟨z, e⟩, eq⟩

theorem statement [GeoAPI] [LAG.SimpleEigenAPI] [ExactLocalCompatibility] : Statement := by
  intro F _ _ p _ I _ A hA sA
  let X := (pi A).withTate
  have h : X.Geometric := (geometric_pi_iff.mpr hA).prod (geometric_tateLine _)
  have s : X.Semisimple := semisimple_prod.mpr ⟨(semisimple_pi _).mpr sA, semisimple_line _⟩
  let j := (IsAlgClosed.lift : AlgClosure ℚ →ₐ[ℚ] QpBar p).toRingHom
  obtain ⟨U, uni⟩ := X.exists_openNormal_coeffUnique
  obtain ⟨g, hg, mx, r⟩ := choose_peak h j U
  have ur := cmFilter_roots (U : Subgroup (AbsGal F)).index Subgroup.index_ne_zero_of_finite
  obtain ⟨E, ok, roots, unity, sq, _, gal, cm⟩ :=
    ((event (j := j) h s).and (r.and (ur.and (sqrt_two.and cmFilter_eventually)))).exists

  have : NumberField E := NumberField.of_module_finite ℚ E
  obtain ⟨⟨v, τ⟩, eq⟩ := pEmbeddingRes_surjective (j.comp (algebraMap E (AlgClosure ℚ)))
  refine ⟨E, inferInstance, this, v, τ.1, gal, cm, sq, τ.2, ?_⟩
  let := normedAlgebraOfIsometry _ τ.2
  let := normedAlgebraOfIsometry _ (isometry_pClosure v.Comp p
    (PEmbedding.nonempty_iff.mp ⟨τ⟩))
  have : IsScalarTower ℚ_[p] v.Comp (QpBar p) :=
    IsScalarTower.of_algebraMap_eq (fun z => ((PEmbedding.algHomEquiv τ).commutes z).symm)
  have : IsGalois v.Comp (QpBar p) := IsGalois.tower_top_of_isGalois ℚ_[p] _ _
  have eq' (x : E) : τ.1 (algebraMap E v.Comp x) = j x :=
    DFunLike.congr_fun eq x
  have a : AtEmbedding j (algebraMap E v.Comp) (algebraMap v.Comp (QpBar p)) := ⟨τ.2, eq'⟩
  have sp : ∀ᶠ u in 𝓝 g, Splits v.Comp X u := by
    refine neighborhood h.isContinuous mx ?_ (trace h (ok.here .self).2.2 a)
      (fun f => isometry_of_isAlgebraic f.toAlgHom)
    intro x hx
    obtain ⟨z, rfl⟩ := roots x hx
    exact ⟨_, eq' z⟩

  intro Y t
  obtain ⟨geo, _, w⟩ := ok.here t
  constructor
  · intro u good n
    constructor
    · obtain ⟨z, hz, e⟩ := (w.over geo).good u good n
      exact ⟨⟨z, hz⟩, (eq' _).trans e⟩
    · obtain ⟨z, hz, e⟩ := w.coeff u ((WeilDegree.frob _)⁻¹) n
      rw [charpoly_eq, geo.wd_roots_frob_inv good] at e
      rw [charpoly_eq]
      exact ⟨⟨z, hz⟩, (eq' _).trans e⟩
  · obtain ⟨M, m⟩ := descend ok a U uni hg sp
      (fun z hz => by obtain ⟨w,rfl⟩ := unity j z hz; exact ⟨_, eq' w⟩) t
    exact ⟨M, (isContinuous_map_iff τ.2.isEmbedding.isInducing).mp
      (m.isContinuous_iff.mpr geo.isContinuous), m⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.FixedPrime
