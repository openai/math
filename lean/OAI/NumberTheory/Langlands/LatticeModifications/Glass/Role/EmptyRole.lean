module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.NilTone

/-!
# An empty role costs one
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open Crystal
variable [U.CI] {X : Role U r} (e : X.A.slots = ∅) (N : Stand r.v ∅)
include e

lemma nilReady (b : Audio f C P v) : X.Ready b N := by
  have rich : X.Rich b N := rich_of_core (fun z _ s t => ⟨_, (nilTone e b N s z t).1.covers⟩)
  refine ready_of_chord rich ?_
  intro z hz y _ s a d ha hd eq t u
  have m := (rich.track (N.goodCone.toWing hz) s).mono
  rw [Subsingleton.elim y z, Subsingleton.elim (a • z + d • z) z]
  rcases le_total t u with h|h
  · refine (m ?_).trans le_sup_right
    calc
      _ ≤ a*u+d*u := by gcongr
      _ = u := by rw [← add_mul, eq, one_mul]
  · refine (m ?_).trans le_sup_left
    calc
      _ ≤ a*t+d*t := by gcongr
      _ = t := by rw [← add_mul, eq, one_mul]

set_option backward.isDefEq.respectTransparency.types false in
lemma nilSong (P) (v : Viewport U) : X.Anthems f P v N where
  ready q := nilReady e N q.b
  ring z _ h _ := by
    refine ⟨_, Set.countable_singleton (nilList e), fun q => ?_⟩
    have e := (nilTone e q.b N 0 z h).2.1
    exact ⟨by rintro _ rfl; exact e.toListOK,
      fun _ hp => ⟨_, rfl, _, e, by simpa⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma nilCost (b : Audio f C P v) :
    X.Opened b N ∧ ∀ z h, rk (X.board b N 0 z h) = max h 0 := by
  have rank := fun z h => (nilTone e b N 0 z h).2.2
  refine ⟨?_, rank⟩
  intro z hz h t tp
  have a : X.rate = 1 := by
    simp [rate, nilA e, Schedule.sigma, Schedule.weight, Schedule.vol, Badges.slots]
  have d := (nilReady e N b).outline 0
  rw [d.clip_eq hz _ tp.le, gap, inf_eq_right.mpr (d.mono hz (sub_le_self h tp.le)),
    rank, rank, a, Stand.area, Finset.prod_of_isEmpty, one_mul, one_mul]
  rcases le_or_gt h 0 with hh|hh
  · rw [max_eq_right hh, max_eq_right ((sub_le_self _ tp.le).trans hh),
      simplexVol_of_nonpos _ hh, mul_zero, sub_zero]
  rw [simplexVol_of_pos _ hh, Fintype.card_eq_zero, Finset.prod_of_isEmpty, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, div_one, mul_one, max_eq_left hh.le]
  exact sub_le_comm.mp (le_max_left ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
