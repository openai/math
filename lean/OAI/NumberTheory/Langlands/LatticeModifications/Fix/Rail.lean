module

public import OAI.NumberTheory.Langlands.AG.Op.Carve
public import OAI.NumberTheory.Langlands.AG.Op.Hull
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Working hypotheses for matrix localization -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space Step

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {K : Type 1} [Field K]
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
  {u v w : List (Step n E)}


/-- Euler expression in the fraction field. -/
abbrev eu (a : Idxs u) : Frac n E ℚ := total (z ℚ) a

variable (p k n E K) in
structure Rail where
  φ : A (torus p k n E) →+* K
  ι : Frac n E ℚ →+* K
  inj : Function.Injective φ
  coeff (c) : φ (charMap p k n E c) = ι (algebraMap _ _ c)
  ring : Set.BijOn (charMap p k n E) Set.univ {x | x ∈ Op.finiteSpan _}
  form (x : A (torus p k n E)) (m : ℤ) :
    x.HasDegree m → ∃ c, Op.Form m c ∧ charMap p k n E c = x
  extend (e : A (torus p k n E) ≃+* A (torus p k n E)) :
    ∃ τ : K ≃+* K, ∀ x, φ (e x) = τ (φ x)
  detect {X Y} {f : X ⟶ latSpace p k n E} {v : Y ⟶ X} {q : Y ⟶ torus p k n E} :
    BRep f → ∀ s : IsPullback v q f (input ..), Function.Injective (Op.baseₗ s)
  count (u v : List (Step n E)) :
    Op.Generates (wordDim u + (wordDim v : ℤ)) (Matches u v) (theater p k u v)
  apart {u : List (Step n E)} {a b : Idxs u} : a ≠ b → Op.Apart (site p k a) (site p k b)
  fundamental (u : List (Step n E)) :
    Op.Ticket φ (chain.orient p k u) (input ..) (fixedChain p k) (fun a => (ι (eu a))⁻¹)


namespace Rail
variable (H : Rail p k n E K)

abbrev price (a : Idxs u) : K := H.ι (eu a)

omit [Finite E] in
lemma eu_ne (a : Idxs u) : eu a ≠ 0 := total_ne_zero (z_injective ℚ) a
lemma price_ne (a : Idxs u) : H.price a ≠ 0 := (map_ne_zero _).mpr (eu_ne a)

lemma chern_image (e : E) (i : Fin n) :
    H.φ (chern (weightLine p k e i) 1) = H.ι (z ℚ e i) := by
  simpa [charMap,z] using H.coeff (MvPolynomial.X (e,i))


private lemma lift_exists : ∃ f : A (torus p k n E) →ₗ[ℚ] Frac n E ℚ,
    ∀ x, x ∈ Op.finiteSpan _ → H.ι (f x) = H.φ x := by
  have hi : Function.Injective (charMap p k n E).toLinearMap :=
    fun _ _ h => H.ring.2.1 trivial trivial h
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨(IsScalarTower.toAlgHom ℚ _ _).toLinearMap.comp g, fun x hx => ?_⟩
  obtain ⟨c,-,rfl⟩ := H.ring.2.2 hx
  change H.ι (algebraMap _ _ (g (charMap _ _ _ _ c))) = _
  rw [show g (charMap _ _ _ _ c) = c from DFunLike.congr_fun hg c,H.coeff]

@[no_expose]
def lift : A (torus p k n E) →ₗ[ℚ] Frac n E ℚ := H.lift_exists.choose

lemma lift_spec {x} (hx : x ∈ Op.finiteSpan _) : H.ι (H.lift x) = H.φ x :=
  H.lift_exists.choose_spec x hx

lemma char_ne {d} (h : d ≠ 0) : H.φ (charMap p k n E d) ≠ 0 := by
  rw [H.coeff]
  exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr h)

end OAI.NumberTheory.Langlands.LatticeModifications.Fix.Rail
