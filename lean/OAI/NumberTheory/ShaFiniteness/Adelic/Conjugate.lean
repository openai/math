module

import OAI.NumberTheory.ShaFiniteness.Green.Galois
public import OAI.NumberTheory.ShaFiniteness.Adelic.Sections

/-!
# Conjugating sections
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module

namespace OAI.NumberTheory.ShaFiniteness

variable {X : Type*} (act : AutC → X → X)

/-- Conjugate section. -/
def conjFn (g : AutC) (f : X → ℂ) : X → ℂ :=
  fun x => g (f (act g⁻¹ x))

theorem conjFn_one (h : ∀ x, act 1 x = x) (f : X → ℂ) :
    conjFn act 1 f = f := by ext; simp [conjFn,h]

theorem conjFn_mul (h : ∀ u v x, act (u*v) x = act u (act v x))
    (g g' : AutC) (f : X → ℂ) :
    conjFn act (g*g') f = conjFn act g (conjFn act g' f) := by
  ext
  simp [conjFn, h]

theorem conjFn_smul (g : AutC) (a : ℂ) (f : X → ℂ) :
    conjFn act g (a • f) = g a • conjFn act g f := by
  ext
  simp [conjFn]

theorem conjFn_sum {ι : Type*} (g : AutC) (s : Finset ι) (f : ι → X → ℂ) :
    conjFn act g (∑ i ∈ s, f i) = ∑ i ∈ s, conjFn act g (f i) := by
  ext
  simp [conjFn, Finset.sum_apply]

variable {act} {K : Amb} {f : X → ℂ}

theorem covariant_iff_conj :
    Covariant act K f ↔ ∀ g, Fixes g K → conjFn act g f = f := by
  constructor
  · intro h g hg
    ext x
    exact (congrArg g (h _ hg.inv x)).trans (g.apply_symm_apply _)
  · intro h g hg x
    have t := congrFun (h _ hg.inv) x
    rw [conjFn, inv_inv] at t
    exact (g.apply_symm_apply _).symm.trans (congrArg g t)

theorem Covariant.conj {g} (h : Covariant act K f) (hg : Fixes g K) : conjFn act g f = f :=
  covariant_iff_conj.mp h g hg

end OAI.NumberTheory.ShaFiniteness
