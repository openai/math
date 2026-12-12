module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths

/-!
# Finite orbits

*Arithmetic estimates* §4.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
open MarkedSystems

/-- A finite orbit of arithmetic monodromy. Models possible
translates of marked data (e.g. on lattice reductions). -/
structure Dart (H : Hall) where
  I : Type
  [finite : Finite I]
  [nonempty : Nonempty I]
  act : H.Anchor →* Equiv.Perm I
  local_act : IsLocallyConstant act
  transitive (i j) : ∃ p, act p i = j

attribute [instance] Dart.finite Dart.nonempty

variable {H : Hall}

namespace Dart

/-- Well-defined translation on the orbit, when the stabilizer
preserves the measurement. `read` here does not need to be an action;
the preservation hypothesis is exactly invariance on multiplication by
the stabilizer on the right. -/
lemma translation (M : Dart H) (i : M.I) {α : Type*} (read : H.Anchor → α)
    (h : ∀ p q, M.act q i = i → read (p * q) = read p) :
    ∃ f : M.I → α, ∀ p, f (M.act p i) = read p := by
  choose t ht using M.transitive i
  refine ⟨read ∘ t, fun p => ?_⟩
  have e : M.act (p⁻¹ * t (M.act p i)) i = i := by simp [ht]
  simpa using h p _ e

/-- Restrict action on a finite set to an orbit. -/
def orbit {I : Type} [Finite I] (act : H.Anchor →* Equiv.Perm I)
    (hc : IsLocallyConstant act) (i : I) : Dart H := by
  let S := {j : I // ∃ p, act p i = j}
  have stab (p : H.Anchor) (j : S) : ∃ q, act q i = act p j.val := by
    rcases j with ⟨_,w,rfl⟩
    exact ⟨p*w, by rw [map_mul]; rfl⟩
  let a : H.Anchor →* Equiv.Perm S := {
    toFun := fun p => {
      toFun := fun j => ⟨_, stab p j⟩
      invFun := fun j => ⟨_, stab p⁻¹ j⟩
      left_inv := fun j => Subtype.ext (by change act p⁻¹ (act p j.val) = _; simp)
      right_inv := fun j => Subtype.ext (by change act p (act p⁻¹ j.val) = _; simp)
    }
    map_one' := Equiv.ext fun j => Subtype.ext (by change act 1 j.val = j.val; simp)
    map_mul' := fun p q => Equiv.ext fun j => Subtype.ext
      (show act (p*q) j.val = act p (act q j.val) by rw [map_mul]; rfl)
  }
  refine {
    I := S
    nonempty := ⟨⟨i,1,by simp⟩⟩
    act := a
    local_act := ?_
    transitive := ?_
  }
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hc p] with q e
    exact Equiv.ext fun j => Subtype.ext (show act q j.val = act p j.val by rw [e])
  · rintro ⟨_,p,rfl⟩ ⟨_,q,rfl⟩
    exact ⟨q*p⁻¹, Subtype.ext (show act (q*p⁻¹) (act p i) = act q i by simp)⟩

end Dart
end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
