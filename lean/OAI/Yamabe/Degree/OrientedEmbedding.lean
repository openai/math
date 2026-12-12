module

public import OAI.Yamabe.Degree.EquationEmbedding
public import OAI.Yamabe.Degree.ComplexDegree
import OAI.Yamabe.Gauge.ProblemEmbedding
import OAI.Yamabe.Gauge.ComplexOrientationTransport

/-!
Signed degree is invariant under an embedding that transports the orientation induced by
the complex symbol.
-/

namespace OAI

public section
noncomputable section

open Yamabe.Manifolds Yamabe.Gauge Analysis.Hilbert

namespace Yamabe.Degree.EquationEmbedding

variable {G H X Y X' Y' W : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

variable (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y)
    (a' : AffineAction H X') (b' : SmoothRepresentation H Y') (f' : X' → Y')
    (ρ : G →G H) (i : X →ᴬ[ℝ] X') (j : Y →L[ℝ] Y') (r : X' →L[ℝ] W)

variable {a b f a' b' f' ρ i j r}

variable {n m : ℤ} (e : EquationEmbedding a b f a' b' f' ρ i j r)

include e

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] [CompleteSpace W] in
lemma velocity_commutes (x ξ) :
    a'.velocity (i x) (ρ.dLie ξ) = i.contLinear (a.velocity x ξ) :=
  vel e.map_config x ξ

variable (hf : FredholmEquation a b f n) (hf' : FredholmEquation a' b' f' m)

include hf hf'

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] [CompleteSpace W] in
lemma equation_commutes (x v) :
    fderiv ℝ f' (i x) (i.contLinear v) = j (fderiv ℝ f x v) :=
  e.eqn_lin hf hf' x v

variable {K : Set X} {K' : Set X'}
    {jg : ComplexStructure (Lie G)} {jx : ComplexStructure X} {jy : ComplexStructure Y}
    {jg' : ComplexStructure (Lie H)} {jx' : ComplexStructure X'} {jy' : ComplexStructure Y'}

/-- The embedding criterion preserves J-degree when

* inclusions are exactly complex-linear;
* at **one** point `x`, the quotient derivative pair is a complex with
  exactly complex-linear operators.

As for absolute degree comparison, require equivalence of orientability and
orbit bijection. -/
theorem signedDegree_eq [Hilbertizable (Lie H)]
    (ks : EssentiallyComplexSymbol a f jg jx jy) (ks' : EssentiallyComplexSymbol a' f' jg' jx' jy')
    (hor : Orientable a b f ↔ Orientable a' b' f')
    (hk : IsolatedLocus a f K) (hk' : IsolatedLocus a' f' K')
    (maps : ∀ x ∈ K, i x ∈ K')
    (inj : ∀ x ∈ K, ∀ y ∈ K, ∀ h, a'.act h (i x) = i y → ∃ g, a.act g x = y)
    (onto : ∀ x' ∈ K', ∃ x ∈ K, ∃ h, a'.act h (i x) = x')
    (jρ : ∀ ξ, ρ.dLie (jg ξ) = jg' (ρ.dLie ξ))
    (ji : ∀ v, i.contLinear (jx v) = jx' (i.contLinear v))
    (jj : ∀ y, j (jy y) = jy' (j y))
    (x : X)
    (zero : ∀ ξ, fderiv ℝ f' (i x) (a'.velocity (i x) ξ) ∈ Set.range j)
    (vl : ∀ ξ, a'.velocity (i x) (jg' ξ) - jx' (a'.velocity (i x) ξ) ∈ Set.range i.contLinear)
    (eq : ∀ v, fderiv ℝ f' (i x) (jx' v) - jy' (fderiv ℝ f' (i x) v) ∈ Set.range j) :
    complexDegree a b f K jg jx jy = complexDegree a' b' f' K' jg' jx' jy' := by
  have habs := (e.embedding_invariance hf hf').degree hor hk hk' maps inj onto
  obtain ⟨p, hp⟩ := e.retraction
  have hm := (e.linear hf hf' hp x).transport_complex_orientation (ks _) (ks' _) jρ ji jj zero vl eq
  have he := e.propagate hf hf' hp (ks.continuous_complexOrientation hf) (ks'.continuous_complexOrientation hf') x hm
  have matchesJ := e.matches_of_transport hf hf' hp hk hk' maps he
  have tr := e.transfer hf hf' hp hk hk' maps inj onto
  simpa using tr.complexDegree_eq hk hk' ks ks' (by rw [habs]) matchesJ

end Yamabe.Degree.EquationEmbedding

end

end

end OAI
