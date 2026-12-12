module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.EvaluationField
public import Mathlib.RingTheory.Etale.Basic

/-!
# Fields of affine coordinates

Coordinate choices with the same algebraic closure give the same differential
span and the same relative transcendence degree. The algebraic closure of the
values of an affine point is unchanged by restricting to algebra generators or
along a formally unramified map.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Fields IntermediateField KaehlerDifferential Set

/-- Two sets of coordinates generate the same algebraically closed subfield of `ℂ`. -/
def SameCoordinateField (s t : Set ℂ) : Prop :=
  (adjoin ℚ s).acl = (adjoin ℚ t).acl

variable {s t : Set ℂ}

theorem sameCoordinateField_iff_forall_subset :
    SameCoordinateField s t ↔
      ∀ (K : CF) [IsAlgClosed K], s ⊆ (K : Set ℂ) ↔ t ⊆ (K : Set ℂ) := by
  have subset_iff (u : Set ℂ) (K : CF) [IsAlgClosed K] :
      u ⊆ (K : Set ℂ) ↔ (adjoin ℚ u).acl ≤ K :=
    (acl_le_algClosed.trans adjoin_le_iff).symm
  constructor
  · intro (h : _ = _) K _
    rw [subset_iff, subset_iff, h]
  · intro h
    have iff_le (K : CF) [IsAlgClosed K] :
        (adjoin ℚ s).acl ≤ K ↔ (adjoin ℚ t).acl ≤ K :=
      (subset_iff s K).symm.trans ((h K).trans (subset_iff t K))
    exact le_antisymm ((iff_le _).mpr le_rfl) ((iff_le _).mp le_rfl)

theorem sameCoordinateField_iff_dSpan_eq :
    SameCoordinateField s t ↔ dSpan ℚ s = dSpan ℚ t := by
  constructor
  · intro (h : _ = _)
    rw [← dSpan_adjoin ℚ s, ← dSpan_acl ℚ (adjoin ℚ s), h, dSpan_acl, dSpan_adjoin]
  · intro h
    apply le_antisymm
    · exact acl_le_acl.mpr (adjoin_le_iff.mpr (dSpan_le_iff.mp h.le))
    · exact acl_le_acl.mpr (adjoin_le_iff.mpr (dSpan_le_iff.mp h.ge))

theorem SameCoordinateField.trdeg_eq (h : SameCoordinateField s t) (K : CF) :
    Algebra.trdeg K (adjoin K s) = Algebra.trdeg K (adjoin K t) := by
  rw [← rank_dSpan, ← rank_dSpan, ← map_dSpan (F := ℚ), ← map_dSpan (F := ℚ),
    sameCoordinateField_iff_dSpan_eq.mp h]

theorem SameCoordinateField.trdeg_rat_eq (h : SameCoordinateField s t) :
    Algebra.trdeg ℚ (adjoin ℚ s) = Algebra.trdeg ℚ (adjoin ℚ t) := by
  rw [← rank_dSpan, ← rank_dSpan, sameCoordinateField_iff_dSpan_eq.mp h]

/-- The coordinates given by algebra generators determine the field of all values. -/
theorem sameCoordinateField_range_generators {A I : Type} [CommRing A] [Algebra qbar A]
    (x : A →ₐ[qbar] ℂ) (a : I → A)
    (ha : Function.Surjective (MvPolynomial.aeval (R := qbar) a)) :
    SameCoordinateField (range x) (range (x ∘ a)) := by
  refine sameCoordinateField_iff_forall_subset.mpr fun K _ =>
    ⟨(range_comp_subset_range a x).trans, fun h => ?_⟩
  rintro _ ⟨b, rfl⟩
  obtain ⟨p, rfl⟩ := ha b
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, x.commutes]
    exact qbar_le_algClosed K c.property
  | add p q hp hq =>
    rw [map_add, map_add]
    exact K.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X]
    exact K.mul_mem hp (h (mem_range_self (f := x ∘ a) i))

/-- Restriction of an affine point along a formally unramified algebra preserves its field. -/
theorem sameCoordinateField_range_algebraMap {A B : Type} [CommRing A] [CommRing B]
    [Algebra qbar A] [Algebra qbar B] [Algebra A B] [IsScalarTower qbar A B]
    [Algebra.FormallyUnramified A B] (x : B →ₐ[qbar] ℂ) :
    SameCoordinateField (range x) (range (x ∘ algebraMap A B)) := by
  refine sameCoordinateField_iff_forall_subset.mpr fun K _ =>
    ⟨(range_comp_subset_range _ x).trans, fun h => ?_⟩
  rintro _ ⟨b, rfl⟩
  let restriction := x.toRingHom.comp (algebraMap A B)
  let := restriction.toAlgebra
  let := x.toRingHom.toAlgebra
  let := (restriction.codRestrict K (fun a => h (mem_range_self a))).toAlgebra
  have : IsScalarTower A B ℂ := .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A K ℂ := .of_algebraMap_eq (fun _ => rfl)
  apply (acl_eq_self K).le
  rw [mem_acl, ← D_eq_zero]
  change D K ℂ (algebraMap B ℂ b) = 0
  rw [← map_D A, Subsingleton.elim (D A B b) 0, _root_.map_zero]

/-- Extend a finite tuple of coordinates to a finite family of algebra generators. -/
theorem exists_generators_extending {A I : Type} [CommRing A] [Algebra qbar A]
    [Algebra.FiniteType qbar A] [Fintype I] (a : I → A) :
    ∃ (J : Type) (_ : Fintype J) (b : J → A) (r : I → J), b ∘ r = a ∧
      Function.Surjective (MvPolynomial.aeval (R := qbar) b) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := qbar) (A := A)
  refine ⟨I ⊕ s, inferInstance, Sum.elim a Subtype.val, Sum.inl, rfl, ?_⟩
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
  exact top_unique (hs.ge.trans (Algebra.adjoin_mono fun x hx => ⟨.inr ⟨x, hx⟩, rfl⟩))

/-- Horizontal panels determine the same field of outputs whenever their inputs have the
same field and their discrepancy spans coincide. -/
theorem Panel.sameCoordinateField_inputs_outputs (p q : Panel)
    (hp : ∀ i, (p.chart i).Horizontal) (hq : ∀ i, (q.chart i).Horizontal)
    {x : p.Base} {y : q.Base} (hx : x ∈ p.dom) (hy : y ∈ q.dom)
    (inputs : SameCoordinateField (p.inputs x) (q.inputs y))
    (span : p.discrepancySpan x = q.discrepancySpan y) (s : Set ℂ) :
    SameCoordinateField (s ∪ p.inputs x ∪ p.outputs x) (s ∪ q.inputs y ∪ q.outputs y) := by
  rw [sameCoordinateField_iff_dSpan_eq, Set.union_assoc, Set.union_assoc,
    dSpan_union, dSpan_union ℚ s,
    ← p.dSpan_inputs_sup_W x (fun i => (hp i).det _ (hx i)),
    ← q.dSpan_inputs_sup_W y (fun i => (hq i).det _ (hy i)),
    sameCoordinateField_iff_dSpan_eq.mp inputs, span]

/-- Field and differential invariance under changes of affine coordinates. -/
structure AffineCoordinateRules : Prop where
  generators {A I : Type} [CommRing A] [Algebra qbar A]
    (x : A →ₐ[qbar] ℂ) (a : I → A)
    (ha : Function.Surjective (MvPolynomial.aeval (R := qbar) a)) :
    SameCoordinateField (range x) (range (x ∘ a))
  restrict {A B : Type} [CommRing A] [CommRing B] [Algebra qbar A] [Algebra qbar B]
    [Algebra A B] [IsScalarTower qbar A B] [Algebra.FormallyUnramified A B]
    (x : B →ₐ[qbar] ℂ) :
    SameCoordinateField (range x) (range (x ∘ algebraMap A B))
  subset_iff {s t : Set ℂ} : SameCoordinateField s t ↔
    ∀ (K : CF) [IsAlgClosed K], s ⊆ (K : Set ℂ) ↔ t ⊆ (K : Set ℂ)
  dSpan_eq {s t : Set ℂ} (h : SameCoordinateField s t) : dSpan ℚ s = dSpan ℚ t
  trdeg_rat_eq {s t : Set ℂ} (h : SameCoordinateField s t) :
    Algebra.trdeg ℚ (adjoin ℚ s) = Algebra.trdeg ℚ (adjoin ℚ t)
  trdeg_eq {s t : Set ℂ} (h : SameCoordinateField s t) (K : CF) :
    Algebra.trdeg K (adjoin K s) = Algebra.trdeg K (adjoin K t)
  panel (p q : Panel) (hp : ∀ i, (p.chart i).Horizontal) (hq : ∀ i, (q.chart i).Horizontal)
    {x : p.Base} {y : q.Base} (hx : x ∈ p.dom) (hy : y ∈ q.dom)
    (inputs : SameCoordinateField (p.inputs x) (q.inputs y))
    (span : p.discrepancySpan x = q.discrepancySpan y) (s : Set ℂ) :
    SameCoordinateField (s ∪ p.inputs x ∪ p.outputs x) (s ∪ q.inputs y ∪ q.outputs y)
  extend_generators {A I : Type} [CommRing A] [Algebra qbar A] [Algebra.FiniteType qbar A]
    [Fintype I] (a : I → A) :
    ∃ (J : Type) (_ : Fintype J) (b : J → A) (r : I → J), b ∘ r = a ∧
      Function.Surjective (MvPolynomial.aeval (R := qbar) b)

theorem affineCoordinateRules : AffineCoordinateRules where
  generators := sameCoordinateField_range_generators
  restrict := sameCoordinateField_range_algebraMap
  subset_iff := sameCoordinateField_iff_forall_subset
  dSpan_eq := sameCoordinateField_iff_dSpan_eq.mp
  trdeg_rat_eq := SameCoordinateField.trdeg_rat_eq
  trdeg_eq := SameCoordinateField.trdeg_eq
  panel := Panel.sameCoordinateField_inputs_outputs
  extend_generators := exists_generators_extending


end OAI.NumberTheory.Transcendence.IteratedPeriods
