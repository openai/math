module
public import OAI.NumberTheory.RankCircuits.LT.Match.Shot
public import OAI.NumberTheory.RankCircuits.LT.Finite.Gate

/-! Commuting spectral panel and centralizers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes}

inductive Kind
  | ball
  | t
  | adj

namespace Kind

def op (k : Kind) (j : Key K S) : Parcel K :=
  match k with
  | .ball => j.v.eK
  | .t => j.v.T
  | .adj => star j.v.T

variable (k k' : Kind) (j j' : Key K S)

lemma cell : (k.op j).Local {j.loc} := by
  cases k
  · exact j.v.eK_local
  · exact j.v.T_local
  · exact j.v.T_local.star

lemma left : j.v.eK * k.op j = k.op j := by
  cases k
  · exact j.v.eK_mul_self
  · exact j.v.eK_mul_T
  · simpa only [star_mul, Spot.star_eK, op] using congrArg star j.v.T_mul_eK

lemma right : k.op j * j.v.eK = k.op j := by
  cases k
  · exact j.v.eK_mul_self
  · exact j.v.T_mul_eK
  · simpa only [star_mul, Spot.star_eK, op] using congrArg star j.v.eK_mul_T

lemma ball_commute : Commute j.v.eK (k.op j) :=
  (k.left j).trans (k.right j).symm

lemma commute : Commute (k.op j) (k'.op j') := by
  by_cases h : j ≠ j'
  · exact (k.cell j).commute (k'.cell j') (Key.sep h)
  push Not at h
  subst j'
  cases k with
  | ball => exact k'.ball_commute j
  | t =>
    cases k'
    · exact (t.ball_commute j).symm
    · exact .refl _
    · exact j.v.T_commute_star
  | adj =>
    cases k'
    · exact (adj.ball_commute j).symm
    · exact j.v.T_commute_star.symm
    · exact .refl _

lemma iw_commute : Commute j.v.eI (k.op j) := by
  calc
    _ = k.op j := by
      conv_lhs => rhs; rw [← k.left j]
      rw [← mul_assoc, Spot.eI_mul_eK, k.left]
    _ = _ := by
      conv_rhs => lhs; rw [← k.right j]
      rw [mul_assoc, Spot.eK_mul_eI, k.right]

end Kind

inductive Gen (S : Set Nat.Primes) : Parcel K → Prop
  | center (z) : Gen S (point (GL2.scalar z))
  | fin (k : Kind) (j : Key K S) : Gen S (k.op j)
  | sky (v : Spot K none) (h : Knob) : Gen S (h.ade v)

def panel (K : Type) [Field K] [NumberField K] (S : Set Nat.Primes) : Set (Parcel K) :=
  {A | Gen S A}

variable {A B : Parcel K}

def Quiet (S : Set Nat.Primes) (A : Parcel K) : Prop :=
  ∀ ⦃X⦄, Gen S X → Commute A X

namespace Quiet

lemma make
    (fin : ∀ k (j : Key K S), Commute A (Kind.op k j))
    (sky : ∀ (v : Spot K none) (h : Knob), Commute A (h.ade v)) :
    Quiet S A := by
  intro X h
  cases h with
  | center _ => exact (scalar_commute ..).symm
  | fin k j => exact fin k j
  | sky v h => exact sky v h

lemma mul (a : Quiet S A) (b : Quiet S B) : Quiet S (A*B) :=
  fun _ h => (a h).mul_left (b h)

lemma bell (C : Amp (Ade K)ˣ) : Quiet S (Match.bell C) :=
  fun _ _ => bell_commute ..

lemma pad (a : Pad S A) : Quiet S A :=
  make (fun k j => a.rooted.commute (k.cell _) j.bad)
    (fun v _ => (a.rooted.mono fin_bad).commute (knob_local _ _) (fin_arch v))

lemma iw (j : Key K S) : Quiet S j.v.eI := by
  apply make
  · intro k j'
    by_cases e : j = j'
    · subst j'; exact k.iw_commute j
    · exact j.v.eI_local.commute (k.cell j') (Key.sep e)
  · exact fun _ _ => j.v.eI_local.commute (knob_local _ _) (j.arch _).symm

end Quiet

lemma Gen.quiet (a : Gen S A) : Quiet S A := by
  cases a with
  | center => exact fun _ _ => scalar_commute ..
  | fin k j =>
    exact .make (fun _ _ => k.commute ..)
      (fun _ _ => (k.cell j).commute (knob_local _ _) (j.arch _).symm)
  | sky v h =>
    refine .make (fun k j => (knob_local v h).commute (k.cell j) (j.arch v)) ?_
    intro v' h'
    by_cases e : v = v'
    · subst v'; exact h.commute_ade v h'
    · exact (knob_local v h).commute (knob_local v' h')
        (Set.disjoint_singleton.mpr fun he => by cases he; contradiction)

lemma Gen.star (a : Gen S A) : Gen S (star A) := by
  cases a with
  | center z =>
    rw [star_point, ← map_inv]
    exact .center _
  | fin k j =>
    cases k
    · rw [Kind.op, Spot.star_eK]; exact .fin .ball _
    · exact .fin .adj _
    · rw [Kind.op, star_star]; exact .fin .t _
  | sky v h =>
    rw [Knob.star_ade]
    exact .sky _ _

end OAI.NumberTheory.RankCircuits.LT.Match
