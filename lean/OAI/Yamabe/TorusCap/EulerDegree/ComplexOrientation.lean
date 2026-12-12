module

public import OAI.Yamabe.TorusCap.EulerComparisonTransport
public import OAI.Yamabe.Degree.ComplexDegree

/-!
Complex orientations are preserved by the Euler comparison for a change of gauge group.
-/

namespace OAI

namespace Yamabe.TorusCap.EulerDegree

open Yamabe.Fredholm Yamabe.Gauge

section

/-! ## Choosing the auxiliary data `s` and `B` -/

variable {G H X Y V : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {i : H →L[ℝ] G} {p : G →L[ℝ] V}
    {P : OperatorPair G X Y} {Q : OperatorPair H X (Y × V)}
    {jg : ComplexStructure G} {jh : ComplexStructure H} {jx : ComplexStructure X} {jy : ComplexStructure Y} {jv : ComplexStructure V}

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem Change.complexComparison (c : Change i p P Q)
    (hP : P.EssentiallyComplex jg jx jy) (hQ : Q.EssentiallyComplex jh jx (jy.prod jv))
    (hi : ∀ ξ, i (jh ξ) = jg (i ξ)) (hp : ∀ ξ, p (jg ξ) = jv (p ξ)) :
    ∃ s B, SplitComparison i p P Q s B ∧ (∀ ξ, s (jg ξ) = jh (s ξ)) ∧ EssentiallyComplexLinear B jx jg := by
  -- Choose complex-linear retraction.
  obtain ⟨t, ht⟩ := c.split.left
  let s := complexLinearPart t jg jh
  have hs := complexLinearPart_comm t jg jh
  have hl : Function.LeftInverse s i := by
    intro ξ
    rw [complexLinearPart_apply, ← hi, ht, ht, jh.sq, sub_neg_eq_add, smul_add, ← add_smul]
    norm_num
  -- Adjust a gauge row to match the added equation on projecting by p.
  refine ⟨s, _, c.stage hl (c.good.admissible_complexGaugeFixing hP.1), hs, ?_⟩
  have he := split_iso c.split hl
  have hprod (ξ) : (p.prod s) (jg ξ) = jv.prod jh ((p.prod s) ξ) :=
    Prod.ext (hp _) (hs _)
  have hk : EssentiallyComplexLinear (p.prod s).inverse (jv.prod jh) jg := by
    apply EssentiallyComplexLinear.of_comm
    intro ξ
    apply he.bijective.injective
    rw [he.self_apply_inverse, hprod, he.self_apply_inverse]
  have hR : EssentiallyComplexLinear (extra Q) jx jv :=
    EssentiallyComplexLinear.comp (.of_comm (fun _ => rfl)) hQ.2
  exact hk.comp (hR.prod (EssentiallyComplexLinear.comp (.of_comm hs) OperatorPair.essentiallyComplexLinear_complexGaugeFixing))

-- Transport preserves orientations induced by complex structures.
private theorem Change.swap_preserves_orientation (c : Change i p P Q)
    (hP : P.EssentiallyComplex jg jx jy) (hQ : Q.EssentiallyComplex jh jx (jy.prod jv))
    (hi : ∀ ξ, i (jh ξ) = jg (i ξ)) (hp : ∀ ξ, p (jg ξ) = jv (p ξ)) :
    swap i p P Q (P.essentiallyComplexOrientation jg jx jy) = Q.essentiallyComplexOrientation jh jx (jy.prod jv) := by
  obtain ⟨s, B, d, hs, hB⟩ := c.complexComparison hP hQ hi hp
  apply (Q.viaRow (s ∘L B)).injective
  rw [d.via_swap, OperatorPair.via_essentiallyComplexOrientation c.good hP d.adm hB,
    OperatorPair.via_essentiallyComplexOrientation c.isFredholm_lift hQ d.upAdm (EssentiallyComplexLinear.comp (.of_comm hs) hB)]
  -- Augmented operators compare by a complex-linear isomorphism.
  exact DetOrientation.map_essentiallyComplexOrientation (c.good.augmentation_fredholm d.adm) (hP.augment hB)
    Function.bijective_id d.iso.bijective d.square
    (fun _ => rfl) (fun _ => Prod.ext (Prod.ext rfl (hp _)) (hs _))

end

/-! ## Applied to degree -/

open Yamabe.Degree Yamabe.Manifolds

variable {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    {η : H →G G}
    {X Y V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a : AffineAction G X} {b : SmoothRepresentation G Y} {σ : SmoothRepresentation H V}
    {f : X → Y} {r : X → V}
    {jg : ComplexStructure (Lie G)} {jh : ComplexStructure (Lie H)}
    {jx : ComplexStructure X} {jy : ComplexStructure Y} {jv : ComplexStructure V}

/-- Specialize the signed law to orientations from complex structures.
We assume the optional absolute degrees are either both defined or both undefined. -/
public theorem Law.signedComparison
    {p : Lie G →L[ℝ] V} {S T : Set X} {N : ℕ}
    (h : Law η p a b σ f r S T N) (d : GaugeFixing η p a σ r)
    (down : IsolatedLocus a f S)
    (hs : EssentiallyComplexSymbol a f jg jx jy)
    (hi : ∀ ξ, η.dLie (jh ξ) = jg (η.dLie ξ)) (hp : ∀ ξ, p (jg ξ) = jv (p ξ))
    (hu : EssentiallyComplexSymbol (a.pull η) (stack f r) jh jx (jy.prod jv))
    (hn : absDegree? (a.pull η) (target η b σ) (stack f r) T = none ↔
      absDegree? a b f S = none) :
    complexDegree (a.pull η) (target η b σ) (stack f r) T jh jx (jy.prod jv) =
      N * complexDegree a b f S jg jx jy := by
  by_cases h0 : absDegree? a b f S = none
  · rw [complexDegree_eq_zero h0, complexDegree_eq_zero (hn.mpr h0), mul_zero]
  have h1 := hn.not.mpr h0
  rw [absDegree?_eq_none_iff, not_not] at h0 h1
  have e : liftMarking η p r (complexOrientation a f jg jx jy) =
      complexOrientation (a.pull η) (stack f r) jh jx (jy.prod jv) :=
    funext fun x => (d.change_global h0.1 x).swap_preserves_orientation (hs x) (hu x) hi hp
  rw [complexDegree_eq h1.1 h1.2, complexDegree_eq h0.1 h0.2, ← e]
  exact h _ (hs.valid h0.1 h0.2 down)

end Yamabe.TorusCap.EulerDegree

end OAI
