module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.List
public import OAI.NumberTheory.ABC.Transport.EvenFibers

public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Transport (Match EvenFibers)
open OAI.NumberTheory.ABC.Decoder NumberField

variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}

section

variable {P : Family d s}

/-- Repeat a ride in parallel along an even-fiber map. -/
theorem Ride.pullback {x y : ι → G d A} (t : Ride K P x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    Ride K P (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : Ride K P (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    Ride.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact u.reindex (e.trans (.prodComm _ _))

namespace Shuttle

variable {x : ι → G d A} {y : κ → G d A}

/-- One pair of equal-length expansions suffices. -/
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : Ride K P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle K P x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact (t.pullback ha).reindex₂ e d

/-- No expansion needed. -/
theorem of_ride_self [Nonempty ι] {w : ι → G d A} (t : Ride K P x w h ℓ) :
    Shuttle K P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t

theorem of_match [Nonempty ι] (P : Family d s) {w : ι → G d A}
    (hm : Match x w ℓ) :
    Shuttle K P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)

theorem refl [Nonempty ι] (P : Family d s) (x : ι → G d A) :
    Shuttle K P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)

theorem symm (t : Shuttle K P x y h ℓ D) : Shuttle K P y x h ℓ D :=
  ⟨t.pos, t.right, t.left, fun hd hf hg => (t.ride hd hg hf).symm⟩

theorem mono (t : Shuttle K P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle K P x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).mono hh hl⟩

theorem enlarge (t : Shuttle K P x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Shuttle K P x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩

/-- Compose at fixed length-divisibility parameter. -/
theorem trans_same {z : τ → G d A} (t : Shuttle K P x y h ℓ D)
    (u : Shuttle K P y z h' ℓ' D) :
    Shuttle K P x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact (t.ride hd hf ha).trans (u.ride hd ha hg)

/-- Compose by multiplying length-divisibility parameters. -/
theorem trans {z : τ → G d A} (t : Shuttle K P x y h ℓ D)
    (u : Shuttle K P y z h' ℓ' E) :
    Shuttle K P x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))

end Shuttle

end

/-- Simultaneous left translation. -/
theorem Shuttle.leftTranslate {P : Family d s} {x : ι → G d A} {y : κ → G d A}
    (t : Shuttle K P x y h ℓ D) (a : G d A) :
    Shuttle K P (a * x ·) (a * y ·) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).leftTranslate a⟩

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
