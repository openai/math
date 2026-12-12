module

public import OAI.NumberTheory.Vojta.Comparison.Numerical
public import OAI.NumberTheory.Vojta.Geometry.Numerical.GeometricThreshold
import OAI.NumberTheory.Vojta.Geometry.Numerical.ThresholdInvariance
import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.HeightAndFiniteness
import OAI.NumberTheory.Vojta.KrullDimension
import OAI.NumberTheory.Vojta.Geometry.Lang.GenericPoints

/-! # Geometric results -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (thresholdComparison exceptional_valid thresholds_valid)

variable {X Y : Scheme.{0}}
variable {L : X.Line} {M : X.Modules}

variable {V : Scheme.{0}} {k : Type} [Field k] [CharZero k]
variable {π : X ⟶ sp k} {D : Set X}

private lemma tested_iff (h : IsClosed D) (i : Y ⟶ X) :
    Tested π D i ↔
    (IsIntegral Y ∧ IsClosedImmersion i ∧ Nontrivial Y) ∧
    i ⁻¹' Geometry.badUnion π D ≠ Set.univ := by
  rw [Tested, positiveDimensional_iff, exceptionalUnion_eq _ h]

section Threshold

variable [IsAlgClosed k]

private lemma slopes_res (r : Represents L M) {i : Y ⟶ X} {f : V ⟶ Y}
    (hf : Geometry.Resolves (i ≫ π) (i ⁻¹' D) f) :
    slopes (logK (i ≫ π) (i ⁻¹' D) f) (pb (f ≫ i) M) =
      slopes' (Geometry.logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D)) ((f ≫ i).lineMap L) := by
  have := hf.integral
  have := hf.projective
  exact slopes_eq (f ≫ i ≫ π) (represents_logCanonical hf) (r.pull _)

private lemma samples_sup (h : IsClosed D) (r : Represents L M) :
    sSup '' samples π D M = Geometry.thresholds π D L := by
  ext t
  constructor
  · rintro ⟨_, ⟨Y, i, hi, V, f, hf, rfl⟩, rfl⟩
    obtain ⟨⟨a, b, c⟩, e⟩ := (tested_iff h i).mp hi
    have hf := (resolution_iff (h.preimage i.continuous)).mp hf
    exact ⟨Y, a, c, i, b, e, V, f, hf, congrArg sSup (slopes_res r hf)⟩
  · rintro ⟨Y, a, c, i, b, e, V, f, hf, rfl⟩
    exact ⟨_, ⟨Y, i, (tested_iff h i).mpr ⟨⟨a, b, c⟩, e⟩, V, f,
      (resolution_iff (h.preimage i.continuous)).mpr hf, rfl⟩,
      congrArg sSup (slopes_res r hf)⟩

private lemma good [IsIntegral X] [IsProjective π]
    (h : IsClosed D) (r : Represents L M) {t : ℝ}
    (g : Geometry.GoodTau π D L t) :
    InfSupFacts π D M t where
  pos := g.pos
  genuine_inf := by rw [samples_sup h r]; exact g.isGLB
  genuine_sup := by
    rintro _ ⟨Y, i, hi, V, f, hf, rfl⟩
    obtain ⟨⟨a, b, c⟩, e⟩ := (tested_iff h i).mp hi
    have hf := (resolution_iff (h.preimage i.continuous)).mp hf
    rw [slopes_res r hf]
    exact (g.bound i e f hf).2.isLUB
  independent i hi _ _ f hf f' hf' := by
    obtain ⟨⟨a, b, c⟩, e⟩ := (tested_iff h i).mp hi
    have hf := (resolution_iff (h.preimage i.continuous)).mp hf
    have hf' := (resolution_iff (h.preimage i.continuous)).mp hf'
    rw [slopes_res r hf, slopes_res r hf']
    exact (thresholdComparison π).independent D L t g i e f hf f' hf'

end Threshold

lemma slopeThreshold_eq (π : X ⟶ sp k) (h : IsClosed D) (r : Represents L M) :
    slopeThreshold π D M = Geometry.tau π D L :=
  congrArg sInf (samples_sup (h.preimage (proj π).continuous) (r.pull _))

attribute [local instance] IsProjective.isProper IsProjective.of_isClosedImmersion

private lemma char {K : Type} [Field K] (i : sp K ⟶ sp k) : CharZero K :=
  letI : Algebra k K := (Scheme.pt.toRingHom ⟨i⟩).toAlgebra
  charZero_of_injective_algebraMap (algebraMap k K).injective

private lemma moreFacts [IsProjective π] [GeometricallyIntegral π]
    (h : IsClosed D) (hne : D ≠ Set.univ) (pair : Pair π D) :
    PairFacts π D := by
  have hp := (logGeneralTypePair_iff π h).mp pair
  have H := (exceptional_valid π h hne).props hp
  refine {
    closed := by rw [exceptionalLocus_eq π h]; exact H.closed
    ne_univ := by rw [exceptionalLocus_eq π h]; exact H.ne_univ
    subset := by rw [exceptionalLocus_eq π h]; exact H.subset
    geometric := ?_
    tau_valid := ?_
  }
  · intro K _ _ Y p q i sq
    have : CharZero K := char i
    rw [exceptionalLocus_eq π h, exceptionalUnion_eq p (h.preimage q.continuous)]
    exact H.baseChange_algClosed sq
  · intro N l a d
    obtain ⟨L, r⟩ := isLine_iff_exists_representation.mp l
    have := QuasiCompact.compactSpace_of_compactSpace π
    have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
    have : Nontrivial X := (OAI.NumberTheory.Vojta.nontrivial_iff_topologicalKrullDim_pos X).mpr d
    have g := thresholds_valid π D h hne hp L (r.ample_iff.mp a)
    have := (Geometry.Lang.geom_test π).mp (by infer_instance)
    rw [slopeThreshold_eq π h r]
    exact good (h.preimage (proj π).continuous) (r.pull _) g

private lemma facts [IsProjective π] [GeometricallyIntegral π]
    (h : IsClosed D) (hne : D ≠ Set.univ) :
    GeometricFacts π D where
  independent f hf := by
    have hf := (resolution_iff h).mp hf
    have H := exceptional_valid π h hne
    rw [generalType_iff π h, res_big_iff hf, H.big_iff hf, H.geom_iff]
  pair_iff := by
    rw [logGeneralTypePair_iff π h, generalType_iff π h]
    exact (exceptional_valid π h hne).geom_iff
  baseChange := by
    intro K _ Y p q i sq
    have := char i
    rw [logGeneralTypePair_iff π h, logGeneralTypePair_iff p (h.preimage q.continuous)]
    exact (exceptional_valid π h hne).baseChange sq
  tau_iso _ _ l e := by
    obtain ⟨_, r⟩ := isLine_iff_exists_representation.mp l
    rw [slopeThreshold_eq π h r, slopeThreshold_eq π h (r.trans e)]
  pair := moreFacts h hne

lemma projective (π : X ⟶ sp k) [IsProjective π] : ProjectiveFacts π where
  proper := by infer_instance
  relative f := by
    rw [projective_iff, projective_iff]
    exact (IsProjective.comp_iff f π).symm
  sub _ _ := (projective_iff _).mpr (by infer_instance)
  geom_projective := (projective_iff _).mpr (by infer_instance)
  proj_surjective := by
    have : Surjective (barMap k) := ⟨fun _ => ⟨Classical.ofNonempty, Subsingleton.elim _ _⟩⟩
    infer_instance
  integral_iff := Geometry.Lang.geom_test π
  alg_closed := Geometry.geom_integral_of_closed π
  resolution D h h' := by
    obtain ⟨V, f, hf, hi⟩ := Geometry.exists_resolves_projective π h h'
    exact ⟨V, f, (resolution_iff h).mpr hf, hi⟩
  geometric _ := facts
  numerical := numerical π

end OAI.NumberTheory.Vojta.Comparison
