module

public import OAI.Yamabe.Gauge.EmbeddingOrientation
public import OAI.Yamabe.Gauge.ComplexPairOrientation
import Mathlib.Tactic.Module

/-!
A compatible embedding of linearized pairs transports their complex orientations by
averaging the comparison maps with their conjugates.
-/

namespace OAI

noncomputable section

namespace Yamabe.Gauge.OperatorPair.Embedding
open Function Yamabe.Fredholm

/-! ## Operator inclusions -/

section Operator

variable {X Y X' Y' : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    {jx : ComplexStructure X} {jy : ComplexStructure Y} {jx' : ComplexStructure X'} {jy' : ComplexStructure Y'}
    {D : X →L[ℝ] Y} {D' : X' →L[ℝ] Y'}
    {i : X →L[ℝ] X'} {j : Y →L[ℝ] Y'}

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
private lemma averaged_square_commutes
    (ji : ∀ x, i (jx x) = jx' (i x)) (jj : ∀ y, j (jy y) = jy' (j y))
    (hs : ∀ x, D' (i x) = j (D x)) (x) :
    complexLinearPart D' jx' jy' (i x) = j (complexLinearPart D jx jy x) := by
  rw [complexLinearPart_apply, complexLinearPart_apply, ← ji, hs, hs, map_smul, map_sub, jj]

/-- A quasi-isomorphic inclusion with exactly complex quotient carries
J-orientations to J-orientations. -/
private lemma map_carries (hf : D.IsFredholm) (hk : EssentiallyComplexLinear D jx jy)
    (hq : D.IsQuasiIso D' i j) (hi : Injective i) (hj : Injective j)
    (ji : ∀ x, i (jx x) = jx' (i x)) (jj : ∀ y, j (jy y) = jy' (j y))
    (hex : ∀ x, D' (jx' x) - jy' (D' x) ∈ j.range) :
    DetOrientation.map D D' i j (DetOrientation.essentiallyComplexOrientation D jx jy) = DetOrientation.essentiallyComplexOrientation D' jx' jy' := by
  apply DetOrientation.map_essentiallyComplexOrientation_of_quasiIso hf hk _ ji jj
  intro t
  let A := complexLinearPart D' jx' jy'
  -- On the segment from complex-linear part back to D', quotient operator
  -- stays constant by exact complex-linearity. So inclusion of operators
  -- remains quasi-isomorphic (quotient acyclic).
  have diff (x) : D' x - segmentAt A D' t x ∈ j.range := by
    have h : D' x - segmentAt A D' t x =
        (((t : ℝ) - 1) * (1 / 2)) • (D' (jx' (jx' x)) - jy' (D' (jx' x))) := by
      dsimp only [A]
      rw [segmentAt_apply, segmentAt, complexLinearPart_apply, ComplexStructure.sq, map_neg]
      module
    rw [h]
    exact j.range.smul_mem _ (hex _)
  apply ContinuousLinearMap.IsQuasiIso.of_injective hi hj
  · intro x
    rw [segmentAt_apply, segmentAt_apply, averaged_square_commutes ji jj hq.comm, hq.comm,
      segmentAt, segmentAt, map_add, map_smul, map_smul]
  · intro x hx
    have h := add_mem (diff x) hx
    rw [sub_add_cancel] at h
    obtain ⟨y, hy⟩ := h
    obtain ⟨v, _, rfl⟩ := hq.rescue x y hy.symm
    exact ⟨v, rfl⟩
  · intro y'
    obtain ⟨y, x, rfl⟩ := hq.span y'
    obtain ⟨z, hz⟩ := diff x
    change j z = _ at hz
    refine ⟨y + z, x, ?_⟩
    rw [map_add, add_assoc, hz, sub_add_cancel]

end Operator

/-! ## OperatorPair inclusions -/

variable {G X Y G' X' Y' W : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {P : OperatorPair G X Y} {Q : OperatorPair G' X' Y'}
    {h : G →L[ℝ] G'} {i : X →L[ℝ] X'} {j : Y →L[ℝ] Y'}
    {r : X' →L[ℝ] W} {p : G' →L[ℝ] G}
    (e : P.Embedding Q h i j r p)
    {jg : ComplexStructure G} {jx : ComplexStructure X} {jy : ComplexStructure Y}
    {jg' : ComplexStructure G'} {jx' : ComplexStructure X'} {jy' : ComplexStructure Y'}
    (hk : P.EssentiallyComplex jg jx jy) (hk' : Q.EssentiallyComplex jg' jx' jy')
    (jh : ∀ g, h (jg g) = jg' (h g))
    (ji : ∀ x, i (jx x) = jx' (i x))
    (jj : ∀ y, j (jy y) = jy' (j y))
    (hz : ∀ g, Q.D (Q.L g) ∈ j.range)
    (hl : ∀ g, Q.L (jg' g) - jx' (Q.L g) ∈ i.range)
    (hd : ∀ x, Q.D (jx' x) - jy' (Q.D x) ∈ j.range)

include hk hk' jh ji jj hz hl hd

-- Replacing compatible rows with their complex-linear parts
omit [CompleteSpace Y] [CompleteSpace Y'] [CompleteSpace W] in
omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace G'] [CompleteSpace X'] in
private lemma averaged_rows {B C} (bc : e.CompatibleRows B C) :
    e.CompatibleRows (complexLinearPart B jx jg) (complexLinearPart C jx' jg') where
  source := bc.source.complexLinearPart hk.1
  target := bc.target.complexLinearPart hk'.1
  comm := averaged_square_commutes ji jh bc.comm
  aligned x hx := by
    -- Modulo the inclusion, L C is identity on the kernel of D (compatibility)
    -- and L, D are complex-linear. Thus L J C J acts by J² = -1 there.
    have hx' : Q.D (jx' x) ∈ j.range := by
      have h : jy' (Q.D x) ∈ j.range := by
        obtain ⟨y, hy⟩ := hx
        change j y = _ at hy
        exact ⟨_, (jj y).trans (congrArg jy'.toCLM hy)⟩
      have hx' := add_mem (hd x) h
      rwa [sub_add_cancel] at hx'
    let g := C (jx' x)
    have h₁ : Q.L g - jx' x ∈ i.range :=
      e.augmented_injective _
        (by rw [map_sub]; exact sub_mem (hz g) hx')
        (by dsimp only [g]; rw [map_sub, bc.aligned _ hx', sub_self])
    have h₂ : jx' (Q.L g - jx' x) ∈ i.range := by
      obtain ⟨y, hy⟩ := h₁
      change i y = _ at hy
      exact ⟨_, (ji y).trans (congrArg jx'.toCLM hy)⟩
    have h₃ := add_mem (hl g) h₂
    rw [map_sub, sub_add_sub_cancel, ComplexStructure.sq] at h₃
    obtain ⟨y, hy⟩ := h₃
    change i y = Q.L (jg' (C (jx' x))) - -x at hy
    have hr := e.annihilates_image y
    rw [hy, map_sub, map_neg, sub_eq_zero] at hr
    rw [complexLinearPart_apply, map_smul, map_smul, map_sub, map_sub, hr, bc.aligned x hx]
    module

/-- Transport preserves the J-orientations when the quotient is a complex
of complex-linear maps. -/
public lemma transport_complex_orientation :
    e.transport (P.essentiallyComplexOrientation jg jx jy) = Q.essentiallyComplexOrientation jg' jx' jy' := by
  obtain ⟨B, C, bc, hB, hC⟩ :
      ∃ B C, e.CompatibleRows B C ∧ (∀ x, B (jx x) = jg (B x)) ∧
        (∀ x, C (jx' x) = jg' (C x)) :=
    ⟨_, _, averaged_rows e hk hk' jh ji jj hz hl hd (e.rows e.target.fix),
      complexLinearPart_comm _ _ _, complexLinearPart_comm _ _ _⟩
  apply (Q.viaRow C).injective
  rw [← bc.transport_eq, via_essentiallyComplexOrientation e.source hk bc.source (.of_comm hB),
    via_essentiallyComplexOrientation e.target hk' bc.target (.of_comm hC)]
  refine map_carries (e.source.augmentation_fredholm bc.source) (hk.augment (.of_comm hB)) bc.quasi
    e.injective_i e.injective_total ji (fun y => Prod.ext (jj y.1) (jh y.2)) ?_
  intro x
  obtain ⟨y, hy⟩ := hd x
  refine ⟨(y, 0), Prod.ext hy ?_⟩
  change h 0 = C (jx' x) - jg' (C x)
  rw [map_zero, hC, sub_self]

end Yamabe.Gauge.OperatorPair.Embedding

end

end OAI
