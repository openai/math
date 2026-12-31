module

public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.GradeDefs
public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Sensor families

For a fixed budget `T`, precision `m`, coefficient prime `ℓ`. Sensors will be
constructed on **all** finite abelian groups killed by `ℓ^m` simultaneously,
compatible with grading by subquotients. Thus the sharp cap (even temperature) `T` on successive
digits can be expressed by the cap when the group is killed by `ℓ`.
This file is just the numerical and tensorial part of the interface; the
analytical part uses chambers.

`p` is the local measurement prime.
At `ℓ ≠ p`, we can simply use the thermal anchor itself.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive

open EN

/-- The additive label is killed by `n`. -/
def Killed (n : ℕ) (D : ALab finiteKit) : Prop :=
  ∀ x : D, n • x = 0

section

variable {n : ℕ} {D E : ALab finiteKit}

lemma Killed.mono (h : Killed n D) {m : ℕ} (hm : n ∣ m) : Killed m D := by
  obtain ⟨k, rfl⟩ := hm
  intro x
  rw [mul_comm, mul_smul, h, smul_zero]

lemma Killed.prod (h : Killed n D) (h' : Killed n E) : Killed n (D.prod E) :=
  fun x => Prod.ext (h x.1) (h' x.2)

lemma Killed.of_injective (h : Killed n E) (f : D →+ E) (hf : Function.Injective f) :
    Killed n D := by
  intro x
  apply hf
  rw [map_nsmul, h, map_zero]

lemma Killed.of_surjective (h : Killed n D) (f : D →+ E) (hf : Function.Surjective f) :
    Killed n E := by
  intro x
  obtain ⟨y, rfl⟩ := hf x
  rw [← map_nsmul, h, map_zero]

end

/-- Initial reference state family (totalized). -/
abbrev Family (G : Geo finiteKit) :=
  (D : ALab finiteKit) → State G D.lab

/-- Sensor compatibility and cap properties at fixed parameters (for `m`
and `T` strictly positive). -/
structure FamilyOK {G : Geo finiteKit} (p ℓ m : ℕ) (T : ℝ)
    (q : Family G) : Prop where
  caps {D} : Killed (ℓ^m) D → Caps D (q D) 0 (m * T)
  digit {D} : Killed ℓ D → q D = anchor G D.lab T
  cap {D} : Killed ℓ D → Caps D (q D) 0 T
  emits {D} : Killed (ℓ^m) D → Emits D (q D) (q D)
  prod {D E} : Killed (ℓ^m) D → Killed (ℓ^m) E →
    q (D.prod E) = q D ⊗ₑ q E
  iso {D E : ALab finiteKit} (e : D ≃+ E) :
    Killed (ℓ^m) D → push (B := E.lab) ⟨e.toEquiv, True.intro⟩ (q D) = q E
  ker {K D E} (f : ALab.Flag K D E) : Killed (ℓ^m) D → f.ker (q D) = q K
  quot {K D E} (f : ALab.Flag K D E) : Killed (ℓ^m) D → f.quot (q D) = q E
  away : p ≠ ℓ → ∀ D, q D = anchor G D.lab T

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
