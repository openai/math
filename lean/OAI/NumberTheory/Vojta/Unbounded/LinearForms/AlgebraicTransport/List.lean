module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition
public import OAI.NumberTheory.ABC.Transport.Match

public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Transport (Match)
open OAI.NumberTheory.ABC.Decoder NumberField

variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G d A} {h h' ℓ ℓ' : ℝ}

section

variable {P : Family d s}

namespace Trip

theorem mono (t : Trip K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip K P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩

theorem trans (t : Trip K P x y h ℓ) (u : Trip K P y z h' ℓ') :
    Trip K P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩

theorem reindex (t : Trip K P x y h ℓ) (e f : κ ≃ ι) :
    Trip K P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩

theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Trip K P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip K P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Trip K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip K P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip K P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

end Trip

namespace Ride

theorem mono (t : Ride K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride K P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩

theorem symm (t : Ride K P x y h ℓ) : Ride K P y x h ℓ :=
  ⟨t.backward, t.forward⟩

/-- Compose and add the two costs. -/
theorem trans (t : Ride K P x y h ℓ) (u : Ride K P y z h' ℓ') :
    Ride K P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward

/-- Reindex both lists independently. -/
theorem reindex₂ (t : Ride K P x y h ℓ) (e f : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩

/-- Reindex both lists together. -/
theorem reindex (t : Ride K P x y h ℓ) (e : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ e) h ℓ :=
  t.reindex₂ e e

/-- Agreement up to permutation and a small exceptional set. -/
theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Ride K P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩

theorem refl (P : Family d s) (x : ι → G d A) : Ride K P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩

/-- Batch separate transports, indexed by the first factor of a product. -/
theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Ride K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩

end Ride

end

section Translation

variable {P : Family d s}

theorem Trip.leftTranslate (t : Trip K P x y h ℓ) (g : G d A) :
    Trip K P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩

/-- Simultaneous left translation of both lists. -/
theorem Ride.leftTranslate (t : Ride K P x y h ℓ) (g : G d A) :
    Ride K P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩

end Translation

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
