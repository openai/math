module

public import OAI.NumberTheory.Langlands.FamilyStatement
public import OAI.NumberTheory.Langlands.LAG.Linear
public import OAI.NumberTheory.Langlands.ImagSplit
public import OAI.NumberTheory.Langlands.Operations
public import OAI.NumberTheory.Langlands.GM.Component
public import Mathlib.FieldTheory.LinearDisjoint
public import OAI.NumberTheory.Langlands.OpenNumberField
public import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.ImaginaryQuadratic
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import OAI.NumberTheory.Langlands.ClosureHom.OfIntermediate
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Family supplements: companions under restriction, uniform trace field
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open IntermediateField

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

private lemma generates (e : ClosureHom F L) (U : Subgroup (AbsGal F))
    (h : (fixedField U).LinearDisjoint (e.image e.finite)) : U ⊔ e.range = ⊤ := by
  let T := U ⊔ e.range
  have z : fixedField T = ⊥ := by
    apply bot_unique
    rw [← h.inf_eq_bot]
    apply le_inf (fixedField_le le_sup_left)
    rw [← InfiniteGalois.fixedField_fixingSubgroup (e.image e.finite),
      ClosureHom.fixingSubgroup_image]
    exact fixedField_le le_sup_right
  have c := T.isClosed_of_isOpen (T.isOpen_of_mem_nhds (Filter.mem_of_superset
    ((e.isOpen_range e.finite).mem_nhds e.range.one_mem)
    (show e.range ≤ T from le_sup_right)))
  have b : (fixedField T).fixingSubgroup = T :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, c⟩
  exact b.symm.trans (by rw [z, fixingSubgroup_bot])

/-- In particular for disjointness from the component field. -/
theorem imaginaryRestriction (E : IntermediateField ℚ (AlgClosure ℚ))
    [FiniteDimensional ℚ E] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (e : ClosureHom ℚ K),
      ImagQuad K ∧ E.LinearDisjoint (e.image e.finite) := by
  obtain ⟨M, h2, _, _, h, _⟩ := exists_split_imaginary_quadratic_many ∅ Set.finite_empty E
  have : NumberField M := { }
  exact ⟨M, inferInstance, inferInstance, .ofIntermediate M,
    ⟨h2.finrank_eq_two, inferInstance⟩, by rwa [ClosureHom.ofIntermediate_image]⟩

open LAG

private lemma dense {k G H : Type} [Field k] [IsAlgClosed k] [Group G] [Group H]
    {X : FRep k G} (f : H →* G) (s : X.Simple)
    (d : ∀ g, X.ρ.toHomUnits g ∈ zClosure k (Set.range (X.ρ.toHomUnits.comp f))) :
    (X.comp f).Simple := by
  apply simple_of_span_range (X := X.comp f) s.dim_pos
  let T : Submodule k (Module.End k X) := Submodule.span k (Set.range (X.comp f).ρ)
  change T = ⊤
  rw [← top_le_iff, ← s.span_range, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  refine zClosure_minimal ?_ ((zClosed_submodule k T).preimage regular_id.units_val) (d g)
  rintro _ ⟨h, rfl⟩
  exact Submodule.subset_span (Set.mem_range_self _)

private lemma closed_of {k G : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [T1Space k] [Group G] [TopologicalSpace G] [ContinuousInv G]
    {X : FRep k G} (h : X.IsContinuous)
    {s : Set (Module.End k X)ˣ} (hs : ZClosed k s) :
    IsClosed (X.ρ.toHomUnits ⁻¹' s) := by
  let := coordTopology k (Module.End k X)
  have c : Continuous X.ρ := by
    let b := Module.Free.chooseBasis k X
    apply continuous_vector (k := k)
    intro f
    have e (g : G) :
        X.ρ g = ∑ i, LinearMap.smulRightₗ (b.coord i) (X.ρ g (b i)) := by
      ext x
      rw [LinearMap.sum_apply]
      conv_lhs => rw [← b.sum_repr x, map_sum]; arg 2; ext; rw [map_smul]
      rfl
    conv => arg 1; ext g; rw [e, map_sum]
    exact continuous_finsetSum _ fun i _ =>
      h (b i) (f.comp (LinearMap.smulRightₗ (b.coord i)))
  apply hs.isClosed.preimage
  exact Units.continuous_iff.mpr ⟨c, c.comp continuous_inv⟩

namespace Components
open GM

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  (X : FRep (QpBar p) (AbsGal F))

def monodromy := zClosureGroup (QpBar p) X.ρ.toHomUnits.range

def connected := idComp (QpBar p) (monodromy X)

def kernel := (connected X).comap X.ρ.toHomUnits

def componentField := fixedField (kernel X)

omit [NumberField F] in
private lemma mem (g) : X.ρ.toHomUnits g ∈ monodromy X :=
  le_zClosureGroup ⟨g, rfl⟩

theorem properties (h : X.IsContinuous) :
    (componentField X).fixingSubgroup = kernel X ∧
      FiniteDimensional F (componentField X) ∧ IsGalois F (componentField X) := by
  have o : IsOpen (kernel X : Set (AbsGal F)) := by
    have hz : ZClosed (QpBar p) (monodromy X : Set (Module.End (QpBar p) X)ˣ) := zClosed_zClosureGroup
    rw [← isClosed_compl_iff, show _ᶜ =
      X.ρ.toHomUnits ⁻¹' ((monodromy X : Set (Module.End (QpBar p) X)ˣ) \ connected X) by
        ext g
        exact (and_iff_right (mem X g)).symm]
    exact closed_of h (zClosed_sdiff hz le_rfl)
  have e : (componentField X).fixingSubgroup = kernel X :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, (kernel X).isClosed_of_isOpen o⟩
  refine ⟨e, (InfiniteGalois.isOpen_iff_finite _).mp (e.symm ▸ o),
    (InfiniteGalois.normal_iff_isGalois _).mp ?_⟩
  rw [e]
  change (((connected X).subgroupOf (monodromy X)).comap
    (X.ρ.toHomUnits.codRestrict _ (mem X))).Normal
  unfold connected
  infer_instance

theorem simple (s : X.Simple) (e : ClosureHom F L)
    (h : (componentField X).LinearDisjoint (e.image e.finite)) :
    (X.galRes e).Simple := by
  let f := X.ρ.toHomUnits
  let H := (f.comp e.galMap.toMonoidHom).range
  have sub : e.range ≤ H.comap f := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  have i : H.IsFiniteRelIndex f.range := by
    constructor
    rw [← Subgroup.index_comap]
    have := e.finiteIndex_range e.finite
    exact (Subgroup.finiteIndex_of_le sub).index_ne_zero
  let S := zClosureGroup (QpBar p) H
  have c : connected X ≤ S := idComp_zClosure_le_of_finiteIndex i
  have b : ⊤ ≤ S.comap f := by
    rw [← generates e (kernel X) h]
    exact sup_le (Subgroup.comap_mono c)
      (sub.trans (Subgroup.comap_mono le_zClosureGroup))
  exact dense e.galMap.toMonoidHom s (fun g => b (show g ∈ (⊤ : Subgroup _) from True.intro))

theorem companions [PeriodRings] [_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.CompanionsOperations] [_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.CompanionsTheorem]
    {Y : FRep (QpBar q) (AbsGal F)} {j j'} (s : X.Simple) (e : ClosureHom F L)
    (h : (componentField X).LinearDisjoint (e.image e.finite))
    (c : X.Companions j Y j') : (Y.galRes e).Simple :=
  (c.operations.galRes e).simple.mp (simple X s e h)

end Components

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Family

open FRep WeilDegree _root_.Filter

/-- In particular we can use the field from compatibility as common
trace field in the polynomial tests. -/
theorem Compatible.field [PeriodRings] [LocalWDData] [LocalWDTheory]
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    {E : IntermediateField ℚ (AlgClosure ℚ)} {I : Type*} {A : I → TraceMember F}
    (h : Compatible E A) (i : I) (f : ClosureHom F K) {V}
    (hv : (A i).Label f V) :
    V.TraceOK ∧ V.TraceField (A i).ι E ∧
    ∀ v, V.Good v → ∃ x : E, V.aFrobTrace v = (A i).ι x := by
  obtain ⟨g, s, t, _, _, m⟩ := h.common i f hv
  have tr (v : FinPlace K) (b : V.Good v) : ∃ x : E, V.aFrobTrace v = (A i).ι x := by
    obtain ⟨M, _, _, r⟩ := m v
    refine ⟨M.r.char (frob _), ?_⟩
    rw [← g.wd_char_frob b, ← (r i hv t).r.char]
    rw [show ((M.map (algebraMap E (AlgClosure ℚ))).map (A i).ι).r =
      (M.r.map _).map _ from rfl, char_map, char_map]
    rfl
  refine ⟨⟨g.isContinuous, g.finitelyRamified, s⟩, ?_, tr⟩
  filter_upwards [degreeOne_le_cofinite g.finitelyRamified.eventually_good] with v b
  obtain ⟨x, e⟩ := tr v b
  exact ⟨_, x.prop, e⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Family
