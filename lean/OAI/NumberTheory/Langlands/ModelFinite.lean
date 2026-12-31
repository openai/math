module

public import OAI.NumberTheory.Langlands.FRep.DescentCriterion
import OAI.NumberTheory.Langlands.RootsBasic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
public import OAI.NumberTheory.Langlands.FRep.FactorsBase
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
public import OAI.NumberTheory.Langlands.FRep.ModelComparisons
public import OAI.NumberTheory.Langlands.FRep.Unique
public import OAI.NumberTheory.Langlands.CMFilter
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.FRepFactors

/-!
# Conditions on the field of definition

Among CM fields, conditions eventually fixing the traces and acquiring
simple roots when connected (via uniqueness on a nonempty open set).
For descent we need similar conditions on all constituents; we use
companions in both directions and finiteness of constituents.
-/

public section

open NumberField Filter

namespace OAI.NumberTheory.Langlands

theorem cmFilter_roots (n : ℕ) (hn : n ≠ 0) :
    ∀ᶠ E : IntermediateField ℚ (AlgClosure ℚ) in cmFilter (AlgClosure ℚ),
      ∀ {q : ℕ} [Fact q.Prime] (k : AlgClosure ℚ →+* QpBar q)
        (z : QpBar q), z ^ n = 1 → ∃ a : E, k a = z := by
  have := NeZero.mk hn
  obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure ℚ) n
  have m : ζ ∈ maximalCM (AlgClosure ℚ) := by
    refine mem_maximalCM_of_norm_sq (Algebra.IsAlgebraic.isAlgebraic _) 1 (fun σ => ?_)
    simp [(h.map_of_injective σ.injective).norm'_eq_one hn]
  filter_upwards [cmFilter_eventually_mem m] with E e q _ k z hz
  obtain ⟨i,-,rfl⟩ := (h.map_of_injective k.injective).eq_pow_of_pow_eq_one hz
  exact ⟨⟨_, pow_mem e i⟩, map_pow k ζ i⟩

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.FRep

open _root_.NumberField _root_.Filter GaloisReciprocity

variable [PeriodRings] {F : Type} [Field F] [NumberField F]
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
  {j : AlgClosure ℚ →+* QpBar p} {k : AlgClosure ℚ →+* QpBar q}
  {E : IntermediateField ℚ (AlgClosure ℚ)}
  {K : Type} [NormedField K] [CompleteSpace K]
  {σ : E →+* K} {τ : K →+* QpBar q}

theorem Companions.select_factor [CompanionsTheorem] [CompanionsOperations] [GeoAPI]
    (c : X.Companions j Y k)
    {B : FRep (QpBar q) (AbsGal F)} (s : B.Simple) (h : B.IsSubquotient Y) :
    ∃ i ∈ X.factors, i.out.Companions j B k := by
  obtain ⟨C,t⟩ := (h.embeds c.ss').exists_ses
  obtain ⟨A,a⟩ := CompanionsTheorem.exists_right
    (c.right.of_subquotient h) s.semisimple k j
  obtain ⟨D,d⟩ := CompanionsTheorem.exists_right
    (c.right.of_subquotient t.isSubquotient_right)
    (t.isSubquotient_right.semisimple c.ss') k j
  have u := c.symm.unique ((a.operations.prod d).operations.iso
    (t.split c.ss').symm (.refl _))
  refine ⟨A.irr (a.simple.mp s), (irr_mem_factors _ _).mpr ?_,
    a.symm.operations.iso (out_cl _).symm (.refl _)⟩
  exact (ses_prod ..).isSubquotient_left.trans u.symm.isSubquotient

variable (Y k E) in
@[expose] def HasRoot : Prop :=
  ∃ (g : AbsGal F) (a : E), (Y.charpoly g).rootMultiplicity (k a) = 1

variable (X j E) in
structure FieldTest : Prop where
  traces : X.WeakTraces j E
  root : X.Simple → X.CoeffUnique Set.univ →
    ∀ {q : ℕ} [Fact q.Prime] {Y : FRep (QpBar q) (AbsGal F)}
      {k : AlgClosure ℚ →+* QpBar q}, X.Companions j Y k → Y.HasRoot k E

variable (X j E) in
structure Managed : Prop extends FieldTest X j E where
  constituents : ∀ {q : ℕ} [Fact q.Prime] {Y : FRep (QpBar q) (AbsGal F)}
    {k : AlgClosure ℚ →+* QpBar q}, X.Companions j Y k →
    ∀ {B : FRep (QpBar q) (AbsGal F)}, B.Simple → B.IsSubquotient Y →
      B.WeakTraces k E ∧ (X.CoeffUnique Set.univ → B.HasRoot k E)

/-- Field enlargement input; tested one representation at a time. -/
class _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.FieldEnlargement : Prop where
  test {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → X.Semisimple → ∀ j, ∀ᶠ E in cmFilter (AlgClosure ℚ), X.FieldTest j E

omit [PeriodRings] [NumberField F] in
theorem eventually_all_factors {α : Type} {l : Filter α}
    {P : FRep (QpBar p) (AbsGal F) → α → Prop}
    (h : ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X → ∀ᶠ a in l, P Y a) :
    ∀ᶠ a in l, ∀ i ∈ X.factors, P i.out a := by
  classical
  have fin : Set.Finite {i | i ∈ X.factors} := by simp
  exact fin.eventually_all.mpr fun i hi => h _ i.simple_out ((X.mem_factors i).mp hi)

theorem eventually_managed [CompanionsTheorem] [CompanionsOperations] [GeoAPI]
    [FieldEnlargement]
    (x : X.Geometric) (s : X.Semisimple) :
    ∀ᶠ E in cmFilter (AlgClosure ℚ), X.Managed j E := by
  have hf : ∀ᶠ E in cmFilter (AlgClosure ℚ), ∀ i ∈ X.factors, i.out.FieldTest j E :=
    eventually_all_factors (P := fun Z => Z.FieldTest j) fun _ hs h =>
      FieldEnlargement.test (x.of_subquotient h) hs.semisimple j
  filter_upwards [FieldEnlargement.test x s j,hf] with E h hf
  refine ⟨h, ?_⟩
  intro q _ Y k c B hs hb
  obtain ⟨i,hi,d⟩ := c.select_factor hs hb
  refine ⟨(hf i hi).traces.transfer d, fun hu => (hf i hi).root i.simple_out ?_ d⟩
  exact hu.tensorGenerated (TensorGenerated.self.isSubquotient ((X.mem_factors i).mp hi))

variable (X j E) in
private def Controlled (H : Subgroup (AbsGal F)) : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {Y : FRep (QpBar q) (AbsGal F)}
    {k : AlgClosure ℚ →+* QpBar q}, X.Companions j Y k →
    ∀ A : FRep (QpBar q) H, A.Simple → A.IsSubquotient (Y.comp H.subtype) →
      (∀ {K : Type} [NormedField K] [CompleteSpace K]
        {σ : E →+* K} {τ : K →+* QpBar q}, AtEmbedding k σ τ →
        ∀ g, A.char g ∈ Set.range τ) ∧
      (X.CoeffUnique H → ∃ g, ∃ a : E, (A.charpoly g).rootMultiplicity (k a) = 1)

variable [GeoAPI] [CompanionsTheorem] [CompanionsOperations] [PNT.FrobeniusDensity]

private theorem controlled_of_managed {L : Type} [Field L] [NumberField L]
    (f : ClosureHom F L) (h : (X.galRes f).Managed j E) :
    X.Controlled j E f.range := by
  intro q _ Y k c A s ha
  let b := f.galMap.toMonoidHom.rangeRestrict
  have surj : Function.Surjective b := MonoidHom.rangeRestrict_surjective _
  have t : (A.comp b).Simple := (simple_comp_iff _ surj).mpr s
  have hb : (A.comp b).IsSubquotient (Y.galRes f) := (isSubquotient_comp_iff A (Y.comp _) surj).mpr ha
  have d := c.operations.galRes f
  obtain ⟨tr,rt⟩ := h.constituents d t hb
  constructor
  · intro K _ _ σ τ e g
    obtain ⟨g,rfl⟩ := surj g
    rw [← char_comp]
    exact tr.char_range (Companions.refl (d.right.of_subquotient hb) t.semisimple k) e g
  · intro hu
    have hu' := hu.comp f.galMap.toMonoidHom (f.isOpenEmbedding_galMap f.finite).isOpenMap
    have hr : f.galMap.toMonoidHom ⁻¹' (f.range : Set _) = Set.univ := by
      exact Set.eq_univ_of_forall fun x => ⟨x,rfl⟩
    rw [hr] at hu'
    obtain ⟨g,a,hg⟩ := rt hu'
    rw [charpoly_comp] at hg
    exact ⟨_,a,hg⟩

variable [FieldEnlargement]

private theorem eventually_controlled (x : X.Geometric) (s : X.Semisimple)
    (H : OpenSubgroup (AbsGal F)) :
    ∀ᶠ E in cmFilter (AlgClosure ℚ), X.Controlled j E H := by
  obtain ⟨L, _, f, h, hf⟩ := ClosureHom.exists_range H
  let := f.base.toAlgebra
  have : Module.Finite F L := h
  have : NumberField L := NumberField.of_module_finite F L
  have hs : (X.galRes f).Semisimple := (semisimple_comp_iff_of_finiteIndex _ _).mpr s
  rw [← hf]
  exact (eventually_managed (x.galRes f) hs).mono fun _ => controlled_of_managed f

theorem eventually_descends (x : X.Geometric) (s : X.Semisimple) :
    ∀ᶠ E : IntermediateField ℚ (AlgClosure ℚ) in cmFilter (AlgClosure ℚ),
      ∀ {q : ℕ} [Fact q.Prime] {Y : FRep (QpBar q) (AbsGal F)}
        {k : AlgClosure ℚ →+* QpBar q}, X.Companions j Y k →
        ∀ {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
          [Algebra K (QpBar q)] [IsGalois K (QpBar q)]
          {σ : E →+* K}, AtEmbedding k σ (algebraMap K (QpBar q)) →
          Y.Descends (algebraMap K (QpBar q)) := by
  obtain ⟨U,hu⟩ := X.exists_openNormal_coeffUnique
  let N : Subgroup (AbsGal F) := U
  let f := QuotientGroup.mk' N
  have fin : (Set.Ici N).Finite := (Set.finite_range (Subgroup.comap f)).subset fun H h =>
    ⟨H.map f, Subgroup.comap_map_eq_self (by simpa [f] using (show N ≤ H from h))⟩
  have hm : ∀ᶠ E in cmFilter (AlgClosure ℚ), ∀ H ∈ Set.Ici N, X.Controlled j E H := by
    refine fin.eventually_all.mpr fun H h =>
      eventually_controlled x s ⟨H, ?_⟩
    exact H.isOpen_of_mem_nhds (mem_of_superset (U.isOpen.mem_nhds U.one_mem) h)
  filter_upwards [hm, cmFilter_roots N.index Subgroup.index_ne_zero_of_finite] with E h r
  intro q _ Y k c K _ _ _ _ _ σ l
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine descends_criterion c.ss' N (fun z hz => by
      obtain ⟨a,rfl⟩ := r k z hz
      exact ⟨_, l.extends_coeff a⟩)
    (fun H hh A ha hb => (h H hh c A ha hb).1 l)
    (fun A ha hb => ?_)
  obtain ⟨g,a,hg⟩ := (h N Set.self_mem_Ici c A ha hb).2 hu
  exact ⟨g,σ a,by rw [l.extends_coeff]; exact hg⟩

end OAI.NumberTheory.Langlands.FRep
