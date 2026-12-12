module

public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.Localization.Ideal

/-!
# Points and equations under localization

* Lifting matrices given descent of entries of matrix and inverse.
* Clearing denominators in polynomials.
* Localizing ideals of GL relations; in particular the generic fiber cut out by the
  integral equations really has ideal the rational equations.
-/

public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial

variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]

theorem exists_GL_map (f : R →+* S) (hf : Function.Injective f)
    (g : GL n S) (hg : ∀ i, glEntries g i ∈ Set.range f) :
    ∃ h, GeneralLinearGroup.map f h = g := by
  choose a ha using hg
  let M (b : Bool) : Matrix n n R := of fun i j => a (b,i,j)
  have h₀ : f.mapMatrix (M false) = g.val := Matrix.ext fun i j => ha (false,i,j)
  have h₁ : f.mapMatrix (M true) = g.inv := Matrix.ext fun i j => ha (true,i,j)
  have hi : Function.Injective (f.mapMatrix (m := n)) :=
    fun _ _ h => Matrix.ext fun _ _ => hf (congrFun (congrFun h _) _)
  refine ⟨⟨M false, M true, hi ?_, hi ?_⟩, Units.ext h₀⟩
  · rw [_root_.map_mul, _root_.map_one, h₀, h₁, g.val_inv]
  · rw [_root_.map_mul, _root_.map_one, h₀, h₁, g.inv_val]

attribute [local instance] algebraMvPolynomial

variable {σ : Type*}

theorem clear_poly_denoms (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (p : MvPolynomial σ S) :
    ∃ r ∈ M, ∃ q, MvPolynomial.map (algebraMap R S) q = C (algebraMap R S r) * p := by
  obtain ⟨⟨q, y, r, hr, rfl⟩, h⟩ := IsLocalization.surj (M.map <| C (σ := σ)) p
  refine ⟨r, hr, q, ?_⟩
  rw [mul_comm]
  simpa only [MvPolynomial.algebraMap_def, map_C] using h.symm

theorem clear_poly_denoms_int (p : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ q, MvPolynomial.map (algebraMap ℤ ℚ) q = (d : MvPolynomial σ ℚ) * p := by
  obtain ⟨d, hd, q, h⟩ := clear_poly_denoms (nonZeroDivisors ℤ) p
  exact ⟨d, nonZeroDivisors.ne_zero hd, q, by simpa using h⟩

theorem map_GLRelations_localization (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    [Algebra R ℂ] [Algebra S ℂ] [IsScalarTower R S ℂ]
    (s : Set (GL n ℂ)) :
    (GLRelations R s).map (MvPolynomial.map (algebraMap R S)) = GLRelations S s := by
  rw [← comap_GLRelations R S, ← MvPolynomial.algebraMap_def]
  exact IsLocalization.map_under (M.map (C (σ := Bool × n × n))) _ _

theorem map_GLRelations_int (s : Set (GL n ℂ)) :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ ℚ)) = GLRelations ℚ s :=
  map_GLRelations_localization (nonZeroDivisors ℤ) s

end OAI.NumberTheory.Transcendence.Groups
