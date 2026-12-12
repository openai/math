module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Basic
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Reindexing

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open NumberField AlgebraicTransport OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)

variable {s d : ℕ} [NeZero s] {P : Family d s}
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable {ι C N : Type} [Fintype ι] [Fintype C] [Fintype N]
variable {h δ : ℝ}

private theorem columns {u v : C × N → G d R}
    (r : ∀ n, Ride K P (fun c ↦ u (c, n)) (fun c ↦ v (c, n)) h δ) :
    Ride K P u v h δ :=
  have swapped : Ride K P (u ∘ Prod.swap) (v ∘ Prod.swap) h δ := Ride.batch r
  swapped.reindex (.prodComm C N)

public theorem diagram [Nonempty ι] [Nonempty C] [Nonempty N]
    {x : ι → G d R} {z : G d R} (comm : ∀ g, z * g = g * z)
    (u v : C × N → G d R)
    (stable : ∀ a, Match x (fun i ↦ x i * u a) δ)
    (move : ∀ c, Ride K P (fun n ↦ u (c, n)) (fun n ↦ v (c, n)) h δ)
    (turn : ∀ n, Match (fun c ↦ v (c, n)) (fun c ↦ z * v (c, n)) δ) :
    Shuttle K P x (fun i ↦ z * x i) (2 * h) (5 * δ) (Fintype.card (ι × C × N)) := by
  let X (a : ι × C × N) := x a.1
  let U a := X a * u a.2
  let V a := X a * v a.2
  have insert : Ride K P X U 0 δ :=
    columns fun a ↦ Ride.of_match P (stable a)
  have along : Ride K P U V h δ :=
    Ride.batch fun i ↦ (Ride.batch move).leftTranslate (x i)
  have vertical : Ride K P V (fun a ↦ z * V a) 0 δ := by
    have r : Ride K P v (fun b ↦ z * v b) 0 δ :=
      columns fun n ↦ Ride.of_match P (turn n)
    refine Ride.batch fun i ↦ ?_
    simpa only [V, X, ← mul_assoc, comm] using r.leftTranslate (x i)
  have top := insert.trans along
  have bottom := top.symm.leftTranslate z
  exact Shuttle.of_ride EvenFibers.fst EvenFibers.fst
    (((top.trans vertical).trans bottom).mono (le_of_eq (by ring)) (le_of_eq (by ring)))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
