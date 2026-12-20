module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Geometry
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Detection
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Away
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Beacon
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Coil

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Rotor

variable [FiberAPI] [MicAPI X]

variable {p : Primes} (pq : p ≠ q)
include pq

lemma wild_cart (w : V p) (h : Glacier.Held q (ball q 1) w)
    (τ) (b : τ ∈ wild q) :
    Glacier.bow q τ (wild_le_inertia q b) • w - w ∈ cart p q := by
  obtain ⟨_,o,_,r,_,e,m⟩ := Page.depth_one pq h
  obtain ⟨_,l,_,ripe⟩ := Page.to_ripe e
  have i := wild_le_inertia q b
  rw [← croon_cv i]
  exact (ripe.wild_cover (o.cool pq) (croon_verse i) b (m.up l)).cartier o ((r.smul _).sub r)

lemma rotor_cart (w : V p) (h : Glacier.Held q (ball q 1) w) :
    ∑ i ∈ Finset.range (q.val+1),
      Glacier.tie q (tau q) (tau_mem q) (rotor q) (det_rotor q) ^ i • w ∈ cart p q := by
  obtain ⟨_,o,_,r,_,e,m⟩ := Page.depth_one pq h
  obtain ⟨_,l,_,ripe⟩ := Page.to_ripe e
  obtain ⟨P,t,c⟩ := Verse.make (tau_mem q) (det_rotor q)
  rw [← c]
  exact (ripe.rotor_cover (o.cool pq) t (m.up l)).cartier o
    (rep_sum _ _ _ (fun _ _ => by rw [← map_pow]; exact r.smul _))

theorem shelf : Glacier.Shelf q (asleep p q) (cart p q) (toll q) where
  pos := toll_pos q
  anchor := Cart.anchored p q
  residue := Asleep.residue
  r_upper := Asleep.upper
  r_inertia := Asleep.inert
  r_froben := Asleep.froben
  graph := detection pq
  plain := plain_cart pq
  lift := lift_mast pq
  differences _ h a b away _ := differences h a b away
  wild := wild_cart pq
  torus := ⟨rotor q,det_rotor q,order_rotor q,rotor_cart pq⟩

omit pq

theorem geometry : Geometry where
  holds _ _ h := ⟨_,_,_,shelf h⟩

end OAI.NumberTheory.RankCircuits.XL.Fiber
