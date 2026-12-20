module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Tag
public import OAI.NumberTheory.RankCircuits.XL.Seed.Torsion
import OAI.NumberTheory.RankCircuits.XL.North.Eddy
import Mathlib.NumberTheory.PrimesCongruentOne

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter
variable {K : Type} [Field K] [NumberField K]

namespace Tag

/-- Tailor a cyclotomic tag to one prime. -/
lemma match_one (v : V K) (g : Glassy K v.p) {m : ℕ} (hm : 0 < m)
    {z : Phase} (hz : m • z = 0) :
    ∃ t : Tag, v.p ∉ t.bad ∧ (t.hum K).ping v = z := by
  have q : 1 < v.q := by
    rw [v.q_eq]; exact one_lt_pow₀ v.p.prop.one_lt v.f_pos.ne'
  have qm := one_lt_pow₀ q hm.ne'
  let n : ℕ+ := ⟨v.q ^ m - 1,Nat.sub_pos_of_lt qm⟩
  have good : v.p ∉ locked n := by
    rw [mem_locked]
    intro h
    have d : v.p.val ∣ v.q ^ m := dvd_pow
      (by rw [v.q_eq]; exact dvd_pow_self _ v.f_pos.ne') hm.ne'
    have d1 := Nat.dvd_sub d h
    rw [show (n : ℕ) = v.q ^ m - 1 from rfl, Nat.sub_sub_self qm.le] at d1
    exact v.p.prop.not_dvd_one d1
  let a := salute n (fr v.p ^ v.f)
  have val : (a : ZMod n) = v.q := by
    rw [v.q_eq]
    unfold a
    rw [map_pow,Units.val_pow_eq_pow_val,fr,salute_frob _ good,Nat.cast_pow]
  have test (k : ℕ) : a ^ k = 1 ↔ v.q ^ m - 1 ∣ v.q ^ k - 1 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, val, Units.val_one, ← Nat.cast_pow,
      ← Nat.cast_one, eq_comm, ZMod.natCast_eq_natCast_iff]
    exact Nat.modEq_iff_dvd' (one_le_pow₀ q.le)
  have ord : orderOf a = m := by
    rw [orderOf_eq_iff hm, test]
    exact ⟨dvd_rfl, fun k hk p e ↦
      (show v.q ^ k < v.q ^ m from pow_lt_pow_right₀ q hk).not_ge
        (by have := Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_pow₀ q p.ne')) ((test k).mp e); omega)⟩
  obtain ⟨χ,e⟩ := tone_hit (Additive.ofMul a) (x := z) (by
    change orderOf a • z = 0
    rwa [ord])
  exact ⟨⟨n,χ⟩,good,(ping _ v g).trans e⟩

structure Pins (t : Tag) (m : ℕ) (r : Nat.Primes) : Prop where
  bad : t.bad = {r}
  span (x) : t.say x ∈ knots m
  hit (z) : z ∈ knots m → ∃ g ∈ inertia r, t.say (loc r g) = z

lemma pinning {m : ℕ} (hm : 0 < m) (r : Nat.Primes) (d : m ∣ r.val-1) :
    ∃ t : Tag, t.Pins m r := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
  have ord : orderOf a = r.val - 1 := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers a = ⊤ from top_unique (fun x _ ↦ ha x)]
    simp [Nat.card_eq_fintype_card,Nat.totient_prime r.prop]
  obtain ⟨χ,e⟩ := tone_hit (Additive.ofMul a) (x := twine m) (by
    change orderOf a • _ = 0
    rwa [← addOrderOf_dvd_iff_nsmul_eq_zero,twine_order hm,ord])
  let t : Tag := ⟨⟨r.val,r.prop.pos⟩,χ⟩
  have eq (x) : t.say x = χ (Additive.ofMul (cycl₁ r x)) := by
    rw [← salute_prime]; rfl
  refine ⟨t,locked_prime r,fun x ↦ ?_,?_⟩
  · obtain ⟨k,hk⟩ := ha (cycl₁ r x)
    dsimp only at hk
    rw [eq,← hk, ofMul_zpow, map_zsmul,e]
    exact ⟨k,rfl⟩
  · rintro _ ⟨k,rfl⟩
    obtain ⟨g,hg,u⟩ := cycl₁_onto_inertia r (a ^ k)
    exact ⟨g,hg,by rw [eq,u,ofMul_zpow,map_zsmul,e]⟩

lemma pin_freq {m : ℕ} (hm : 0 < m) :
    ∃ᶠ r in cofinite, ∃ t : Tag, t.Pins m r := by
  intro e
  obtain ⟨N,b⟩ := (e.image (fun p : Nat.Primes ↦ p.val)).bddAbove
  obtain ⟨p,hp,hN,h⟩ := Nat.exists_prime_gt_modEq_one N hm.ne'
  exact hN.not_ge (b ⟨⟨p,hp⟩,not_not.mpr
    (pinning hm _ ((Nat.modEq_iff_dvd' hp.one_lt.le).mp h.symm)),rfl⟩)

end Tag
