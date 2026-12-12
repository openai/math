/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
module

public import Mathlib
import OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Series

/-!
# Particular values of the Riemann zeta function

*References:*
- [Wikipedia: Particular values of the Riemann zeta function](https://en.wikipedia.org/wiki/Particular_values_of_the_Riemann_zeta_function)
- [Wikipedia: Apéry's constant](https://en.wikipedia.org/wiki/Ap%C3%A9ry%27s_constant)
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues

private theorem transcendental_odd (n : ℕ) :
    Transcendental ℚ (riemannZeta (2 * n + 3)) := by
  have h := Hoffman.algebraicIndependent_pi_oddZeta.transcendental (some n)
  exact h.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective

/--
$\zeta(2n + 1)$ is irrational for any $n\in\mathbb{N}^{+}$.
-/
theorem irrational_odd (n : ℕ) (hn : 0 < n) :
    ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x := by
  obtain _ | n := n
  · omega
  have he : (Hoffman.mzv [2 * n + 3] : ℂ) = riemannZeta (2 * n + 3) := by
    rw [Hoffman.mzv_singleton (by omega)]
    push_cast
    rfl
  refine ⟨Hoffman.mzv [2 * n + 3], ?_, ?_⟩
  · apply Transcendental.irrational
    apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
    change Transcendental ℚ (Hoffman.mzv [2 * n + 3] : ℂ)
    rw [he]
    exact transcendental_odd n
  · rw [he]
    congr 1
    push_cast
    ring

/--
$\zeta(7)$ is irrational.
-/
theorem irrational_seven : ∃ x, Irrational x ∧ riemannZeta 7 = x := by
  have h := irrational_odd 3 (by decide)
  norm_num at h
  exact h

/--
$\zeta(9)$ is irrational.
-/
theorem irrational_nine : ∃ x, Irrational x ∧ riemannZeta 9 = x := by
  have h := irrational_odd 4 (by decide)
  norm_num at h
  exact h

/--
$\zeta(11)$ is irrational.
-/
theorem irrational_eleven : ∃ x, Irrational x ∧ riemannZeta 11 = x := by
  have h := irrational_odd 5 (by decide)
  norm_num at h
  exact h

/--
Apéry's constant $\zeta(3)$ is transcendental over $\mathbb{Q}$.

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Ap%C3%A9ry%27s_constant)
-/
theorem transcendental_three : Transcendental ℚ (riemannZeta 3) := by
  simpa using transcendental_odd 0

end OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues
