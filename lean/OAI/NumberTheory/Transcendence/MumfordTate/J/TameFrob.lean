module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Cochar
public import Mathlib.FieldTheory.Perfect

/-!
# Cycling through cocharacters by Frobenius

Orbit of a cocharacter under Frobenius, and product around the orbit.
Used to describe the tame torus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Cochar

open Matrix

variable {n : Type*} [DecidableEq n] [Fintype n]
variable {k : Type*} [Field k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

def fr (i : ℕ) (c : Cochar n k) : Cochar n k :=
  c.map (iterateFrobenius k p i)

@[simp] theorem fr_zero (c : Cochar n k) : c.fr p 0 = c := by simp [fr]

theorem fr_one (c : Cochar n k) : c.fr p 1 = c.map (frobenius k p) := by simp [fr]

theorem fr_add (i j : ℕ) (c : Cochar n k) : c.fr p (i + j) = (c.fr p j).fr p i := by
  simp only [fr, iterateFrobenius_add, map_map]

theorem fr_hom_pow (i : ℕ) (c : Cochar n k) (x : kˣ) :
    (c.fr p i).hom (x ^ p ^ i) =
      GeneralLinearGroup.map (iterateFrobenius k p i) (c.hom x) :=
  (map_hom ..).symm

theorem fr_next (i : ℕ) (c : Cochar n k) (x : kˣ) :
    (c.fr p (i + 1)).hom (x ^ p) =
      GeneralLinearGroup.map (frobenius k p) ((c.fr p i).hom x) := by
  rw [Nat.add_comm, fr_add]
  simpa using fr_hom_pow p 1 (c.fr p i) x

theorem pow_surj [PerfectRing k p] (i : ℕ) (x : kˣ) : ∃ y, y ^ p ^ i = x :=
  (Units.mapEquiv (iterateFrobeniusEquiv k p i).toMulEquiv).surjective x

theorem fr_congr [PerfectRing k p] (i : ℕ) {c d : Cochar n k} (h : c.hom = d.hom) :
    (c.fr p i).hom = (d.fr p i).hom := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := pow_surj p i x
  rw [fr_hom_pow, fr_hom_pow, h]

def frProd (b : ℕ) (c : Cochar n k) (x : kˣ) : GL n k :=
  ((List.range b).map (fun i => (c.fr p i).hom (x ^ p ^ i))).prod

@[simp] theorem frProd_zero (c : Cochar n k) (x : kˣ) : c.frProd p 0 x = 1 := rfl

theorem frProd_succ (b : ℕ) (c : Cochar n k) (x : kˣ) :
    c.frProd p (b + 1) x = c.frProd p b x * (c.fr p b).hom (x ^ p ^ b) := by
  simp [frProd, List.range_succ]

theorem frProd_succ' (b : ℕ) (c : Cochar n k) (x : kˣ) :
    c.frProd p (b + 1) x =
      c.hom x * GeneralLinearGroup.map (frobenius k p) (c.frProd p b x) := by
  induction b with
  | zero => simp [frProd_succ]
  | succ b ih =>
    rw [frProd_succ]
    nth_rw 1 [ih]
    rw [pow_succ, pow_mul, fr_next, frProd_succ, map_mul, mul_assoc]

def FrCommute (c : Cochar n k) : Prop :=
  ∀ i j x y, Commute ((c.fr p i).hom x) ((c.fr p j).hom y)

namespace FrCommute
variable {p} {c : Cochar n k} (h : c.FrCommute p)
include h

theorem comm (i b : ℕ) (x y : kˣ) :
    Commute ((c.fr p i).hom x) (c.frProd p b y) := by
  apply Commute.list_prod_right
  intro z hz
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
  exact h ..

theorem frProd_pow (b : ℕ) (x : kˣ) (m : ℕ) :
    c.frProd p b (x ^ m) = c.frProd p b x ^ m := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [frProd_succ, frProd_succ, (h.comm ..).symm.mul_pow,
      ih, pow_right_comm, map_pow]

theorem frProd_fixed {b : ℕ} (hb : (c.fr p b).hom = c.hom)
    {x : kˣ} (hx : x ^ p ^ b = x) :
    GeneralLinearGroup.map (frobenius k p) (c.frProd p b x) =
      c.frProd p b x := by
  have e := (frProd_succ' p b c x).symm
  rw [frProd_succ, hx, ← (h.comm ..).eq, hb] at e
  exact mul_left_cancel e

end FrCommute

end OAI.NumberTheory.Transcendence.MumfordTate.J.Cochar
