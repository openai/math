module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Echoes
public import OAI.NumberTheory.RankCircuits.XL.Gal.Inertia

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

variable (hq : q ≠ p) {r : LRes p q} (Y : Lifting r)

def last (p q : Nat.Primes) := Nat.card (Mat (ZMod p))ˣ * (q.val^2 - 1)

lemma last_pos : 0 < last p q :=
  Nat.mul_pos Nat.card_pos (Nat.sub_pos_of_lt (one_lt_pow₀ q.2.one_lt (by decide)))

lemma last_r (r : LRes p q) (g) : r.rho (g ^ last p q) = 1 := by
  have : r.rho.toHomUnits g ^ last p q = 1 := by
    rw [last, pow_mul, pow_card_eq_one', one_pow]
  rw [map_pow]; exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val this)

include hq in
lemma last_two {i} (hi : i ∈ inertia q) : ((Y.rho i)^(last p q)).trace = 2 := by
  rw [← map_pow, ← Lifting.tr]
  refine spread hi (isClosed_eq (Y.continuous_tr.comp (continuous_pow _)) continuous_const)
    fun n w hw => ?_
  have e := transport hq Y (u := (tau q^n*w)^last p q) (v := (tau q^n)^last p q)
    (by simp [cut_one.mpr hw]) (by rw [last_r,last_r])
  rw [Function.comp_apply, Lifting.tr, e, ← Lifting.tr, ← pow_mul, last, ← mul_assoc]
  exact tau_power hq Y _

private def marked (P : Lifting r → Prop) : Prop :=
  ∃ m : FreeAlgebra ℤ_[p] (GLoc q), ∀ Z : Lifting r, FreeAlgebra.lift ℤ_[p] Z.tr m ≠ 0 ↔ P Z

private lemma both {P Q : Lifting r → Prop} (h : marked P) (k : marked Q) :
    marked (fun Z => P Z ∧ Q Z) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := k
  exact ⟨m*n,fun Z => by rw [map_mul,mul_ne_zero_iff,hm,hn]⟩

private lemma every {A : Type*} [Fintype A] {P : A → Lifting r → Prop}
    (h : ∀ a, marked (P a)) : marked (fun Z => ∀ a, P a Z) := by
  classical
  suffices ∀ s : Finset A, marked (fun Z => ∀ a ∈ s, P a Z) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s _ ih => simpa using both (h a) ih

include hq

private lemma test (hy : Y.Solid) {i} (hi : i ∈ inertia q) :
    marked (fun Z : Lifting r => Z.tr i = Y.tr i) := by
  refine ⟨∑ j ∈ Finset.range (last p q),
    FreeAlgebra.ι ℤ_[p] (i^j) * algebraMap _ _ (unink (Y.tr (i^j))), fun Z => ?_⟩
  have hu (g) : algebraMap ℤ_[p] (QL p) (unink (Y.tr g)) = Y.tr g := (hy.tr _).eq
  simp only [map_sum, map_mul, FreeAlgebra.lift_ι_apply, AlgHom.commutes, hu]
  simp only [Lifting.tr, map_pow]
  exact Two.selector (detY hq Z hi) (detY hq Y hi) last_pos (last_two hq Z hi) (last_two hq Y hi)

lemma selector (hy : Y.Solid) :
    ∃ P : FreeAlgebra ℤ_[p] (GLoc q), ∀ Z : Lifting r,
      FreeAlgebra.lift ℤ_[p] Z.tr P ≠ 0 ↔ Z.profile = Y.profile := by
  obtain ⟨m,hm⟩ := every fun a => both
    (test hq Y hy (wild_le_inertia q (sample r a).2))
    (test hq Y hy (cross q (sample r a).2))
  refine ⟨m, fun Z => (hm Z).trans ⟨fun h => ?_, fun e a =>
    ⟨profile Z e (wild_le_inertia q (sample r a).2), profile Z e (cross q (sample r a).2)⟩⟩⟩
  exact two_tests hq Z Y fun w hw => by
    simpa only [Lifting.tr, map_mul, sample_rho hq Z hw, sample_rho hq Y hw] using h (r.rho w)
