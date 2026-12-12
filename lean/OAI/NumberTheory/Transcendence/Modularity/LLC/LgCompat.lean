module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalDefs
public import OAI.NumberTheory.Transcendence.Modularity.Galois
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob

/-!
# Weak local compatibility

In arithmetic normalization (Artin sends uniformizer to arithmetic Frobenius
modulo inertia; compatibility formulated on all lifts). With `HasParam` for
principal-series or Steinberg parameters, the two Frobenius-semisimple Weil
characters are `α` and `β`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)
open Arith Arith.Local GLq

variable {q : Primes}

/-- Trace/determinant portion of local compatibility. -/
structure Compat (π : Rep.{0} ℂ (GLq q)) (r : GR (GQp q) ℂ) : Prop where
  det : ∀ {χ}, IsCentral π χ → ∀ {x g}, IsArt q x g → (r.det g).val = χ x / ν q x
  trace : ∀ {α β}, HasParam π α β → ∀ {x g}, IsArt q x g → r.tr g = α x + β x

namespace Compat

variable {π : Rep.{0} ℂ (GLq q)} {r : GR (GQp q) ℂ}

lemma det_param (h : Compat π r) {α β} (hp : HasParam π α β)
    {x g} (hg : IsArt q x g) : (r.det g).val = α x * β x := by
  have eq : (r.tr g)^2 - r.tr (g*g) = 2 * (r.det g).val := by
    simp [GR.tr, GR.det, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.det_fin_two]
    ring
  rw [h.trace hp hg, h.trace hp (hg.mul hg), map_mul, map_mul] at eq
  linear_combination -eq/2

end Compat
end OAI.NumberTheory.Transcendence.Modularity
