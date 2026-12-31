module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger.Lantern
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Award
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WTReady.Gate
import OAI.NumberTheory.Langlands.LatticeModifications.Privilege

/-!
Richer twilight version of the coarse Sash authority. No fixed polynomial
tags; can be issued simultaneously (common clock and floor), chosen at
the point of use. It defends any two slots with matching tags,
regardless of colors/sides or presentation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger

open LatticeModifications Wall FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}


open Supply Mandate

/-- Candidate finer authority. -/
structure Badge (g : Config F) (l : g.setup.Scope p) where
  z : Bundle g p
  D : Diadem (g.arcRise l)
  k : Crown D

namespace Badge

variable (b : Badge g l)

abbrev A : Ordnance (g.arcForm l) := b.D.A

structure Good (a : Census) (u : ℕ) : Prop where
  twilight : b.D.stamp.t = (l.twilight u).t
  floor : b.D.floor = u
  fits : b.D.Fits (fun _ => b.z)
  ribbon : (g.ribbon (l.twilight u)).Fits (fun _ => b.z)
  accept : a.accept b.k
  ready : b.A.WTReady

abbrev desk {y} (t : Terrain l y) (c : Face) (z : Bundle g p) :=
  (b.k.table (fun _ => z)).plain c (t.sched.paint c)

/--
Coerce the shape field into defeq. Thus also works directly with site
constructors using that shape. Note: we don't override the actual tags,
just the shape; no need for defeq on b.z!
-/
abbrev _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Site.annual {y} (P : Site l y) : Site l y :=
  { P with s := { P.s with q := { P.s.q with shape := g.slot l } } }

abbrev head {y} (P : Site l y) : Head P.annual where
  neutral := g.shape_neutral l _ _
  D := b.D
  k := b.k

variable {b} {a : Census} {u : ℕ}

lemma Good.depth (h : b.Good a u) :
    b.A.depth = (g.ribbon (l.twilight u)).A.depth := by
  change - Real.log ‖b.D.stamp.t‖ = _
  rw [h.twilight]
  rfl

open Polynomial in
lemma reaches_sign {G : Ground} (K : FieldOver G) (x y : unitBall K.K) (h : y ^ 2 = x ^ 2) :
    Signet.reachesParam K x y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with e | e
  · exact ⟨X, by rwa [aeval_X]⟩
  · exact ⟨-X, by rwa [map_neg, aeval_X]⟩

lemma Good.funded [SpringAPI] (h : b.Good a u) :
    b.D.stamp.Funded := by
  obtain ⟨s, -, hs⟩ := SpringAPI.temperate l 2
  have eq : (s.t 0) ^ 2 = b.D.stamp.t ^ 2 := by
    rw [h.twilight, l.twilight_sq]
    apply Subtype.ext
    change ((s.t 0 : l.field.K)) ^ 2 = _
    rw [hs, sq, ← l.field.scale_add]
    norm_num
    exact Tilt.scale_one p
  exact ⟨s, 0, reaches_sign l.field _ _ eq⟩

lemma Good.enough [SpringAPI] (h : b.Good a u) {m : Threshold} (mu : l.moon m ≤ u)
    {y} (P : Site l y) (e : P.s.q.tag = b.z) : (b.head P).Enough a m := by
  refine ⟨⟨h.funded, ?_, h.accept⟩, Diadem.high (mu.trans_eq h.floor.symm)⟩
  change b.D.Fits (fun _ => P.s.q.tag)
  rw [e]
  exact h.fits

section Pose

variable {y} (P : Site l y)

structure Poses (b : Badge g l) (t : Terrain l y) (j : ℕ) (c : Face) : Prop where
  shape : y j = g.slot l
  slots : c.slots = {j}
  tag : t.venue.tag j = b.z

lemma slot_mem (d) : P.s.slot d ∈ P.annual.s.slots := by
  cases d
  · exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self ..)

lemma stamp_at (h : P.annual.Good) (d) :
    P.t.venue.tag (P.s.slot d) = P.s.q.tag := by
  have hu := slot_mem P d
  exact congrArg Scope.Quake.tag (h.quake hu)

theorem poses_at (h : P.annual.Good) (e : P.s.q.tag = b.z) (d) :
    b.Poses P.t (P.s.slot d) (P.side d) := by
  refine ⟨?_, ?_, (stamp_at P h d).trans e⟩
  · exact congrArg Scope.Quake.shape (h.quake (slot_mem P d))
  · cases d
    · exact h.left
    · exact h.right

end Pose

variable [Bunker.EstateAPI l.ground]

lemma Good.worthy (h : b.Good a u) :
    (b.k.table (fun _ => b.z)).Worthy (a.emblem l) :=
  b.k.worthy h.accept h.fits

lemma Good.active (h : b.Good a u)
    {y} {t : Terrain l y} {j : ℕ} {c : Face}
    (slot : y j = g.slot l) (hs : c.slots = {j}) (hz : t.venue.tag j = b.z)
    (ha : t.Legal c) :
    (b.desk t c (t.venue.tag j)).Active (a.emblem l) t j := by
  rw [hz]
  apply h.worthy.active_plain (g.slot_ordinary l) hs ha
  exact congrArg₂ (Scope.Quake.mk (_l := l)) slot hz

end Badge
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger
