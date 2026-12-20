module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Fleet

/-!
# Lifting the mast reading

Given a Cartier class held on the Iwahori spin group, we want a
Cartier class held on the full integral spin group with the *same*
mast reading (up to tolerance).

First we lift a new class with the same reading on the mast panel,
and trivial on the other panels of our page. This uses our deformation
and algebraization theorem `Fabric.switch`. Then we take a spin trace.
The cost is the order of the mast panel stabilizer in the spin group
image, already covered by our tolerance.

This lifting is a key input for our version of Mazur's principle.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

namespace Page

/-- Mast-panel stabilizer inside integral spin image. -/
def staff (A : Page q) : Subgroup (A.Fleet 0) :=
  (GL2.borel _).comap (A.fleet 0).subtype

lemma staff_cost (A : Page q) (pos : 1 ≤ A.n) :
    Fees q (toll q) (Nat.card A.staff) :=
  (A.fleet_size pos 0).of_dvd (A.staff.card_subgroup_dvd_card)

variable {A : Page q}

lemma staff_iff (i : A.Fleet 0) : i ∈ A.staff ↔ i.reel.1 ∈ flag q A.n := by
  change i.1 ∈ GL2.borel _ ↔ _
  rw [← i.res]
  rfl

variable [FiberAPI]

lemma staff_panel (i : A.Fleet 0) :
    A.panel (whirl i.reel⁻¹) = A.panel (mast q) ↔ i ∈ A.staff := by
  rw [staff_iff, ← inv_mem_iff, mem_flag, ← whirl_one, ← A.line_panel,
    Subgroup.coe_one, line_eq_one]
  rfl

lemma close_read {z g} (o : Octave p n)
    (r : Rep n w f) (t : Rep n z g) (i : A.Fleet 0)
    (u : UnitAt (A.panel (whirl i.reel⁻¹)).W g)
    (h : f-g ∈ (A.panel (whirl i.reel⁻¹)).dust) :
    cxCV (helm i.reel) • w - cxCV (helm i.reel) • z ∈ asleep p q := by
  rw [← smul_sub]
  refine hush_at o ((r.sub t).smul _) (x := 1) ?_
  rw [one_pow]
  apply Tint.make (mast q).fine.ring
  rw [div_one, ← smul_one (helm i.reel), ← smul_sub, div_sub_one t.ne]
  have a : (f-g)/g ∈ (A.panel (whirl i.reel⁻¹)).dust := by
    silk [(A.panel (whirl i.reel⁻¹)).fine.ring]
  have b := (whirl i.reel⁻¹).mem_dust.mp (A.dust_le _ a)
  rw [whirl_w,inv_inv] at b
  exact (mast q).mem_dust.mpr b

lemma Bark.signal (hf : A.Bark n f) (pq : p ≠ q) (o : Octave p n) (r : Rep n w f)
    (pos : 1 ≤ A.n) (h : Glacier.Held q (flag q 1) w) :
    ∃ z g, Rep n z g ∧ A.Bark n g ∧
      A.passengers 0 z - Nat.card A.staff • w ∈ asleep p q := by
  classical
  obtain ⟨_,k,t,u⟩ := Fabric.switch A.smooth (A.tamed (o.cool pq)) hf.fabric (A.panel (mast q))
  have b := Bark.make k
  obtain ⟨_,e⟩ := b.nice.mild.round.wave o
  refine ⟨_,_,e,b,?_⟩
  have sz : Nat.card A.staff = _ :=
    (Nat.card_eq_fintype_card (α := {i // i ∈ A.staff})).trans (Fintype.card_subtype _)
  rw [sz,← Finset.sum_const, Finset.sum_filter, passengers, ← Finset.sum_sub_distrib]
  refine (asleep p q).sum_mem (fun i _ => ?_)
  split
  next m =>
    have fix : cxCV (helm i.reel) • w = w := by
      rw [helm_cv]
      exact h _ _ (flag_anti q pos ((staff_iff i).mp m))
    rw [← fix]
    refine close_read o e r i (hf.vu _) ?_
    rw [(staff_panel i).mpr m]
    exact t
  next m =>
    have one : UnitAt (A.panel (whirl i.reel⁻¹)).W 1 := by
      silk [(A.panel (whirl i.reel⁻¹)).fine.ring]
    simpa only [smul_zero] using close_read o e Rep.one i one (u _ ((staff_panel i).not.mpr m))

end Page

theorem lift_mast [FiberAPI] [MicAPI X] (pq : p ≠ q)
    (w : V p) (hw : w ∈ cart p q) (h : Glacier.Held q (flag q 1) w) :
    ∃ y ∈ cart p q, Glacier.Held q ⊤ y ∧ y - toll q • w ∈ asleep p q := by
  obtain ⟨_,o,_,r,B,k⟩ := Cart.bark hw
  obtain ⟨A,l,e⟩ := exists_ge_ge B (Page.first q 1)
  have pos : 1 ≤ A.n := Page.mono_n e
  obtain ⟨d,t⟩ := (A.staff_cost pos).pay (o.cool pq) r.kill
  obtain ⟨_,_,s,b,a⟩ := (k.up l).signal pq o r pos h
  have r' := (A.caravan 0 s).nsmul d
  have c := ((b.nice.mild.convoy o.pos (Nat.zero_le _)).pow d).depth_zero o.pos rfl
  refine ⟨_, c.cartier o r', ?_, ?_⟩
  · have f := Page.held_of r' o.ne c.mem
    rwa [Page.pare_n, ball_zero] at f
  rw [← t, ← smul_sub]
  exact (asleep p q).nsmul_mem a _

end OAI.NumberTheory.RankCircuits.XL.Fiber
