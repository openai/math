module

import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Terminal

/-!
# A rush accepted at a plinth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

variable {k : ℕ} {A : Badges}

structure Tempo (r : Station I l y) (U : UFrame I) (N : Plinth r.v k) (A : Badges) (a : Badge) : Prop where
  fast : r.Fast U A k a
  accept : (y k).Accepts N.reading (r.s0.side a.col)
  walk : r.walk a ∈ N.cone
  flight : Flight U A r.x r.micro

def rush (r : Station I l y) (β : I → ℝ) (a : Badge) (i : I) :=
  r.rush a i (β i)

def stride (r : Station I l y) (a : Badge) (i : I) :=
  (r.x a).speed (r.micro i a) • r.walk a

lemma rush_eq (r : Station I l y) β a i :
    rush r β a i = β i • stride r a i := (smul_smul ..).symm

namespace Tempo

variable {N : Plinth r.v k} {a : Badge} {i : I} {β : I → ℝ}

lemma obtain_tempo (staff : N.Staffed r A U) (valid : r.Valid U A) :
    ∃ a, Tempo r U N A a := by
  obtain ⟨_, hf, hr⟩ := staff
  exact ⟨_, hf, hr, valid.walk hf.1 hr, valid.flight⟩

variable (t : Tempo r U N A a)
include t

lemma mem : a ∈ A := (Badges.mem_atSlot.mp t.fast.1).1

lemma stride_mem : stride r a i ∈ N.cone :=
  N.goodCone.smul_mem (Chip.speed_pos ..) t.walk

lemma stride_pos (i j) : 0 < stride r a i j :=
  N.goodCone.pos t.stride_mem _

lemma stride_top (j) : Tendsto (fun i => stride r a i j) U.f atTop :=
  ((t.flight.big a t.mem).speed_top _).atTop_mul_const (N.goodCone.pos t.walk j)

lemma rush_mem (h : 0 < β i) : rush r β a i ∈ N.cone := by
  rw [rush_eq]
  exact N.goodCone.smul_mem h t.stride_mem

lemma ray_nonneg (h : 0 < β i) {R : ℝ} (hp : 0 ≤ R) :
    0 ≤ R • rush r β a i :=
  smul_nonneg hp (fun j => (N.goodCone.pos (t.rush_mem h) j).le)

end Tempo

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
