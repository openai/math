module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import OAI.NumberTheory.RankCircuits.XL.Auto.Local

/-!
# Local levels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

namespace GL2

variable (R : Type*) [CommRing R]

/-- Upper triangular subgroup. -/
def borel : Subgroup (GL2 R) where
  carrier := {x | x.c = 0}
  one_mem' := rfl
  mul_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x y hx hy
    simp [hx,hy]
  inv_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x hx
    simp [inv_c,hx]

/-- Mirabolic subgroup. -/
def mira : Subgroup (GL2 R) where
  carrier := {x | x.c = 0 ∧ x.d = 1}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by
    simp only [Set.mem_ofPred_eq]
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    simp [a,b,c,d]
  inv_mem' := by
    simp only [Set.mem_ofPred_eq]
    rintro x ⟨a,b⟩
    constructor
    · simp [inv_c,a]
    · simpa only [mul_d, a,b, zero_mul, one_mul, zero_add, one_d] using congrArg d (mul_inv_cancel x)

end GL2

variable (q : Primes) (n : ℕ)

/-- Principal congruence. -/
def ball : Subgroup (Kq q) := (Kq.res q n).ker

/-- Upper triangular mod q^n. -/
def flag : Subgroup (Kq q) := (GL2.borel _).comap (Kq.res q n)

/-- Bottom row (0,1) mod q^n. -/
def flagOne : Subgroup (Kq q) := (GL2.mira _).comap (Kq.res q n)


instance : (ball q n).Normal := MonoidHom.normal_ker _

lemma mem_ball (k : Kq q) : k ∈ ball q n ↔ Kq.res q n k = 1 := Iff.rfl

lemma mem_flag (k : Kq q) : k ∈ flag q n ↔ residue q n k.c = 0 := Iff.rfl

lemma mem_flagOne (k : Kq q) :
    k ∈ flagOne q n ↔ residue q n k.c = 0 ∧ residue q n k.d = 1 := Iff.rfl

lemma mem_ball_entries (k : Kq q) :
    k ∈ ball q n ↔ residue q n k.a = 1 ∧ residue q n k.b = 0 ∧
      residue q n k.c = 0 ∧ residue q n k.d = 1 := by
  simp [mem_ball, GL2.ext_iff]

lemma ball_le_flagOne : ball q n ≤ flagOne q n :=
  fun k h => ((mem_ball_entries q n k).mp h).2.2

lemma flagOne_le_flag : flagOne q n ≤ flag q n := fun _ h => h.1

lemma ball_le_flag : ball q n ≤ flag q n := (ball_le_flagOne ..).trans (flagOne_le_flag ..)

@[simp] lemma ball_zero : ball q 0 = ⊤ := by
  have : Subsingleton (ZMod (q.val ^ 0)) := by rw [pow_zero]; infer_instance
  exact top_unique fun k _ => (mem_ball _ _ k).mpr (by ext <;> exact Subsingleton.elim ..)

@[simp] lemma flag_zero : flag q 0 = ⊤ := top_unique (by simpa using ball_le_flag q 0)

@[simp] lemma flagOne_zero : flagOne q 0 = ⊤ := top_unique (by simpa using ball_le_flagOne q 0)

lemma isOpen_ball : IsOpen (ball q n : Set (Kq q)) :=
  (isOpen_discrete {1}).preimage (Kq.continuous_res q n)

lemma isOpen_flag : IsOpen (flag q n : Set (Kq q)) :=
  Subgroup.isOpen_mono (ball_le_flag ..) (isOpen_ball ..)

lemma isOpen_flagOne : IsOpen (flagOne q n : Set (Kq q)) :=
  Subgroup.isOpen_mono (ball_le_flagOne ..) (isOpen_ball ..)

lemma Kq.cast_res {m n : ℕ} (h : m ≤ n) (k : Kq q) :
    GL2.map (ZMod.castHom (pow_dvd_pow q.val h) _) (Kq.res q n k) = Kq.res q m k := by
  ext <;> exact castHom_residue q h _

lemma ball_anti : Antitone (ball q) := by
  intro m n h k hk
  rw [mem_ball] at hk ⊢
  rw [← Kq.cast_res q h, hk, map_one]

lemma flag_anti : Antitone (flag q) := by
  intro m n h k hk
  rw [mem_flag] at hk ⊢
  rw [← castHom_residue q h, hk, map_zero]

lemma flagOne_anti : Antitone (flagOne q) := by
  intro m n h k hk
  rw [mem_flagOne] at hk ⊢
  rw [← castHom_residue q h, ← castHom_residue q h k.d, hk.1, hk.2,
    map_zero, map_one]
  exact ⟨rfl,rfl⟩

lemma upper_mem_flag (x : ℤ_[q]) :
    GL2.upper x ∈ flag q n := by simp [mem_flag]

lemma upper_mem_flagOne (x : ℤ_[q]) :
    GL2.upper x ∈ flagOne q n := by simp [mem_flagOne]

lemma diagA_mem_flag (x : ℤ_[q]ˣ) :
    GL2.diagA x ∈ flag q n := by simp [mem_flag]

lemma diagA_mem_flagOne (x : ℤ_[q]ˣ) :
    GL2.diagA x ∈ flagOne q n := by simp [mem_flagOne]

lemma diagD_mem_flag (x : ℤ_[q]ˣ) :
    GL2.diagD x ∈ flag q n := by simp [mem_flag]

lemma scalar_mem_flag (x : ℤ_[q]ˣ) :
    GL2.scalar x ∈ flag q n := by simp [mem_flag]

end OAI.NumberTheory.RankCircuits.XL.Auto
