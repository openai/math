module

public import OAI.Yamabe.ComplexStructures
public import OAI.Yamabe.Fredholm.ComplexContinuity

/-!
# Orienting essentially complex Fredholm operators

Transport the canonical orientation of the complex-linear part to the original operator along a
segment of compact perturbations.
-/

namespace OAI

public section
noncomputable section

open Filter Topology Function unitInterval

namespace Yamabe.Fredholm

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L M : E →L[ℝ] F} {j : ComplexStructure E} {k : ComplexStructure F}

/-- Complex orientation when `EssentiallyComplexLinear L j k`. -/
def DetOrientation.essentiallyComplexOrientation (L : E →L[ℝ] F) (j : ComplexStructure E)
    (k : ComplexStructure F) : DetOrientation L :=
  segmentTransport (complexLinearPart L j k) L (complex _ j.toCLM k.toCLM)

theorem isComplex_complexLinearPart (L : E →L[ℝ] F) (j : ComplexStructure E)
    (k : ComplexStructure F) :
    DetOrientation.IsComplex (complexLinearPart L j k) j.toCLM k.toCLM :=
  ⟨j.sq, k.sq, complexLinearPart_comm L j k⟩

variable [CompleteSpace E] [CompleteSpace F]

theorem DetOrientation.essentiallyComplexOrientation_eq_complex (hL : L.IsFredholm)
    (h : ∀ x, L (j x) = k (L x)) :
    essentiallyComplexOrientation L j k = complex L j.toCLM k.toCLM := by
  rw [essentiallyComplexOrientation, complexLinearPart_eq h, segmentTransport_self hL]

theorem isFredholm_complexLinearPart (hL : L.IsFredholm) (h : EssentiallyComplexLinear L j k) :
    (complexLinearPart L j k).IsFredholm :=
  hL.of_compact_sub h.complexLinearPart_mod_compact

theorem DeterminantLimit.essentiallyComplexOrientation {T : Type*} {l : Filter T}
    {A : T → E →L[ℝ] F} {j' : T → ComplexStructure E} {k' : T → ComplexStructure F}
    (hA : Tendsto A l (𝓝 L)) (hj : Tendsto j' l (𝓝 j)) (hk : Tendsto k' l (𝓝 k))
    (hL : L.IsFredholm) (h : EssentiallyComplexLinear L j k) :
    DeterminantLimit l A (fun t => DetOrientation.essentiallyComplexOrientation (A t) (j' t) (k' t)) L (DetOrientation.essentiallyComplexOrientation L j k) := by
  have hf := isFredholm_complexLinearPart hL h
  exact (DeterminantLimit.complex hf (tendsto_complexLinearPart hA hj hk)
    (ComplexStructure.tendsto_iff.mp hj) (ComplexStructure.tendsto_iff.mp hk) (isComplex_complexLinearPart ..)
      (.of_forall fun _ => isComplex_complexLinearPart ..)).segmentTransport hA
        (hf.segmentAt_compact h.complexLinearPart_mod_compact.symm)

theorem DetOrientation.segmentTransport_essentiallyComplexOrientation
    (hf : ∀ t, (segmentAt L M t).IsFredholm)
    (hL : EssentiallyComplexLinear L j k) (hM : EssentiallyComplexLinear M j k) :
    segmentTransport L M (essentiallyComplexOrientation L j k) = essentiallyComplexOrientation M j k := by
  have h (t : I) : EssentiallyComplexLinear (segmentAt L M t) j k := (hL.smul _).add (hM.smul _)
  have e : pathTransport (segmentAt L M) (essentiallyComplexOrientation _ j k) = essentiallyComplexOrientation _ j k :=
    SignBundle.ContinuousSection.along
      (fun t => DeterminantLimit.essentiallyComplexOrientation ((mixI_continuous L M).tendsto t)
        tendsto_const_nhds tendsto_const_nhds (hf t) (h t)) doriCoherent
  rwa [pathTransport_eq_segmentTransport (segmentAt_straight L M), mixI_zero, mixI_one] at e

variable {E' F' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {L' : E' →L[ℝ] F'} {j' : ComplexStructure E'} {k' : ComplexStructure F'}
  {p : E →L[ℝ] E'} {q : F →L[ℝ] F'}

/-- Naturality provided the quasi-isomorphism persists as both
operators are deformed to their complex-linear parts. -/
theorem DetOrientation.map_essentiallyComplexOrientation_of_quasiIso (hf : L.IsFredholm)
    (h : EssentiallyComplexLinear L j k)
    (hu : ∀ t, (segmentAt (complexLinearPart L j k) L t).IsQuasiIso (segmentAt (complexLinearPart L' j' k') L' t) p q)
    (hp : ∀ x, p (j x) = j' (p x)) (hq : ∀ y, q (k y) = k' (q y)) :
    map L L' p q (essentiallyComplexOrientation L j k) = essentiallyComplexOrientation L' j' k' := by
  have ha := isFredholm_complexLinearPart hf h
  have h0 := hu 0
  rw [mixI_zero, mixI_zero] at h0
  rw [essentiallyComplexOrientation, essentiallyComplexOrientation, map_segmentTransport (ha.segmentAt_compact h.complexLinearPart_mod_compact.symm) hu,
    map_complex ha (isComplex_complexLinearPart ..) (isComplex_complexLinearPart ..) h0 hp hq]

/-- Naturality with respect to complex isomorphisms. -/
theorem DetOrientation.map_essentiallyComplexOrientation (hf : L.IsFredholm)
    (h : EssentiallyComplexLinear L j k)
    (bp : Bijective p) (bq : Bijective q)
    (hu : ∀ x, L' (p x) = q (L x))
    (hp : ∀ x, p (j x) = j' (p x)) (hq : ∀ y, q (k y) = k' (q y)) :
    map L L' p q (essentiallyComplexOrientation L j k) = essentiallyComplexOrientation L' j' k' := by
  apply map_essentiallyComplexOrientation_of_quasiIso hf h _ hp hq
  intro t
  apply ContinuousLinearMap.IsQuasiIso.of_bijective bp bq
  intro x
  have he : complexLinearPart L' j' k' (p x) = q (complexLinearPart L j k x) := by
    rw [complexLinearPart_apply, complexLinearPart_apply, ← hp, hu, hu, map_smul, map_sub, hq]
  rw [segmentAt_apply, segmentAt_apply, he, hu]
  rw [segmentAt, segmentAt, map_add, map_smul, map_smul]

end Yamabe.Fredholm

end

end

end OAI
