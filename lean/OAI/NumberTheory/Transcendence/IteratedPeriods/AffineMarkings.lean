module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticDisk
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineJacobian
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import OAI.NumberTheory.Transcendence.Basic

/-!
# Affine markings and their coordinate charts

A marking uses generators of a smooth coordinate algebra over a field of algebraic numbers.
On a chart the marked point recovers the given affine coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Set Topology Filter

variable {K : IntermediateField ℚ ℂ} {A : Type} [CommRing A] [Algebra K A] {B : Type}

variable {T : Type} [TopologicalSpace T]

/-- The coordinate tuple of a complex point of the affine algebra. -/
def affineCoordinates (a : B → A) (pt : AffineComplexPoint K A) : coordinatePoints K a :=
  ⟨pt ∘ a, pt, rfl⟩

/-- A local marking of an affine variety. Use finite B. -/
structure AffineMarking (a : B → A) (x : T → AffineComplexPoint K A) : Prop where
  field_le_qbar : K ≤ qbar
  smooth : Algebra.Smooth K A
  aeval_surjective : Function.Surjective (MvPolynomial.aeval (R := K) a)
  isLocalHomeomorph : IsLocalHomeomorph (fun t => affineCoordinates a (x t))

/-- A relatively open subset of the complex points in affine coordinates. -/
structure AffineChartMarking {s : Set (B → ℂ)} (a : B → A) (x : s → AffineComplexPoint K A) : Prop extends
    AffineMarking a x where
  coordinates_eq (t : s) : x t ∘ a = t.val


section
variable {S : Type*} [TopologicalSpace S] {s d : Set S} {f : s → d}

omit [TopologicalSpace S] in
private lemma range_eq_preimage (eq : ∀ t, (f t).val = t.val) :
    range f = Subtype.val ⁻¹' s := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact mem_preimage.mpr ((eq t).symm ▸ t.property)
  · intro h
    exact ⟨⟨z.val,h⟩,Subtype.ext (eq _)⟩

private lemma isEmbedding_of_val_eq (eq : ∀ t, (f t).val = t.val) :
    IsEmbedding f := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  simpa only [Function.comp_def,eq] using (show IsEmbedding (fun t : s => t.val) from .subtypeVal)

private lemma isLocalHomeomorph_iff_isOpen_preimage (eq : ∀ t, (f t).val = t.val) :
    IsLocalHomeomorph f ↔ IsOpen ((Subtype.val : d → S) ⁻¹' s) := by
  rw [← range_eq_preimage eq]
  exact ⟨fun h => h.isOpenMap.isOpen_range,
    fun h => (IsOpenEmbedding.mk (isEmbedding_of_val_eq eq) h).isLocalHomeomorph⟩
end

variable {a : B → A} {s : Set (B → ℂ)}

lemma AffineChartMarking.of_isOpen (field_le_qbar : K ≤ qbar) [Algebra.Smooth K A]
    (aeval_surjective : Function.Surjective (MvPolynomial.aeval (R := K) a))
    (isOpen : IsOpen ((Subtype.val : (coordinatePoints K a) → _) ⁻¹' s))
    {x : s → AffineComplexPoint K A} (coordinates_eq : ∀ t, x t ∘ a = t.val) :
    AffineChartMarking a x where
  field_le_qbar := field_le_qbar
  smooth := inferInstance
  aeval_surjective := aeval_surjective
  isLocalHomeomorph := (isLocalHomeomorph_iff_isOpen_preimage coordinates_eq).mpr isOpen
  coordinates_eq := coordinates_eq

lemma AffineChartMarking.isOpen {x : s → AffineComplexPoint K A} (h : AffineChartMarking a x) :
    IsOpen ((Subtype.val : (coordinatePoints K a) → _) ⁻¹' s) :=
  (isLocalHomeomorph_iff_isOpen_preimage h.coordinates_eq).mp h.isLocalHomeomorph

lemma AffineChartMarking.isOpenEmbedding {x : s → AffineComplexPoint K A} (h : AffineChartMarking a x) :
    IsOpenEmbedding (fun t => affineCoordinates a (x t)) :=
  h.isLocalHomeomorph.isOpenEmbedding_of_injective (isEmbedding_of_val_eq h.coordinates_eq).injective

lemma AffineMarking.exists_isOpenEmbedding_chart {x : T → AffineComplexPoint K A} (h : AffineMarking a x) (t : T) :
    ∃ (s : Set (B → ℂ)) (f : s → T),
      IsOpenEmbedding f ∧ t ∈ range f ∧ AffineChartMarking a (x ∘ f) := by
  obtain ⟨e, he, eq⟩ := h.isLocalHomeomorph t
  let L := coordinatePoints K a
  let s := Subtype.val '' e.target
  have isOpen : IsOpen ((Subtype.val : L → _) ⁻¹' s) := by
    rw [preimage_image_eq _ Subtype.val_injective]
    exact e.open_target
  have sub : s ⊆ L := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  let g := Set.inclusion sub
  have tgt (z) : g z ∈ e.target := by
    obtain ⟨w, hw, hw'⟩ := z.property
    rwa [show g z = w from Subtype.ext hw'.symm]
  let f := e.symm ∘ g
  have := h.smooth
  have hw : AffineChartMarking a (x ∘ f) := by
    refine AffineChartMarking.of_isOpen h.field_le_qbar h.aeval_surjective isOpen ?_
    intro z
    have val : affineCoordinates a (x (f z)) = g z :=
      (congrFun eq (f z)).trans (e.right_inv (tgt z))
    exact congrArg Subtype.val val
  refine ⟨s, f, h.isLocalHomeomorph.isOpenEmbedding_of_comp hw.isOpenEmbedding ?_, ?_, hw⟩
  · exact e.symm.continuousOn.comp_continuous (continuous_inclusion sub) tgt
  · exact ⟨⟨_,mem_image_of_mem _ (e.map_source he)⟩, e.left_inv he⟩

namespace AffineMarking
variable {x : T → AffineComplexPoint K A} (h : AffineMarking a x)
include h
open MvPolynomial

lemma eval_induction_on (r : A) {P : (T → ℂ) → Prop}
    (const : ∀ c ∈ K, P (fun _ => c))
    (coord : ∀ b, P (fun t => x t (a b)))
    (add : ∀ f g, P f → P g → P (f + g))
    (mul : ∀ f g, P f → P g → P (f * g)) :
    P (fun t => x t r) := by
  obtain ⟨p,rfl⟩ := h.aeval_surjective r
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, AlgHom.commutes]
    exact const _ c.property
  | add _ _ ih jh =>
    simp only [map_add]
    exact add _ _ ih jh
  | mul_X _ b ih =>
    simp only [map_mul, aeval_X]
    exact mul _ _ ih (coord b)

lemma continuous_eval (r : A) : Continuous (fun t => x t r) := by
  refine h.eval_induction_on r (fun _ _ => continuous_const) (fun b => ?_)
    (fun _ _ => Continuous.add) (fun _ _ => Continuous.mul)
  exact (continuous_apply b).comp (continuous_subtype_val.comp h.isLocalHomeomorph.continuous)

lemma eval_mem_of_coordinates {L : IntermediateField ℚ ℂ} (hKL : K ≤ L)
    (t : T) (mem : ∀ b, x t (a b) ∈ L) (r : A) :
    x t r ∈ L :=
  h.eval_induction_on r (P := fun f => f t ∈ L) (fun _ hc => hKL hc)
    mem (fun _ _ => L.add_mem) (fun _ _ => L.mul_mem)

lemma map_eval_of_coordinates {t u : T} (σ : ℂ ≃+* ℂ)
    (fix : ∀ c ∈ K, σ c = c)
    (coord : ∀ b, σ (x t (a b)) = x u (a b)) (r : A) :
    σ (x t r) = x u r :=
  h.eval_induction_on r (P := fun f => σ (f t) = f u)
    fix coord (fun _ _ hf hg => by rw [Pi.add_apply, Pi.add_apply, map_add, hf, hg])
    (fun _ _ hf hg => by rw [Pi.mul_apply, Pi.mul_apply, map_mul, hf, hg])

end AffineMarking

end OAI.NumberTheory.Transcendence.IteratedPeriods
