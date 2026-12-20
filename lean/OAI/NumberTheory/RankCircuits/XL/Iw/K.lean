module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Color
public import OAI.NumberTheory.RankCircuits.XL.Auto.Flag

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

open Color

variable (p : Primes)
local notation "O" => ℤ_[p]
local notation "q" => ((p.val : O) ^ 2)

lemma entries_inj {R : Type} [CommRing R] : Function.Injective (@entries R _) := by
  intro g h e
  exact GL2.ext (congrFun e 0) (congrFun e 1) (congrFun e 2) (congrFun e 3)

lemma entries_res (n : ℕ) (g : Kq p) :
    entries (Kq.res p n g) = residue p n ∘ entries g := by
  funext i; fin_cases i <;> rfl

lemma irel_iff_res (n) (g h : Kq p) :
    g⁻¹ * h ∈ ball p n ↔ Kq.res p n g = Kq.res p n h := by
  change Kq.res p n _ = 1 ↔ _
  rw [map_mul, map_inv, inv_mul_eq_one]

lemma irel_iff_dvd (n) (g h : Kq p) :
    g⁻¹ * h ∈ ball p n ↔ ∀ i, (p.val : O) ^ n ∣ entries g i - entries h i := by
  rw [irel_iff_res, ← entries_inj.eq_iff, entries_res, entries_res, funext_iff]
  exact forall_congr' fun i => residue_eq_iff p n _ _

lemma iball_iff_dvd (n) (g : Kq p) :
    g ∈ ball p n ↔ ∀ i, (p.val : O) ^ n ∣ entries g i - entries 1 i := by
  simpa only [mul_one, Subgroup.inv_mem_iff] using irel_iff_dvd p n g 1

lemma prism_mem (v) : prism p v ∈ ball p 2 := by
  rw [iball_iff_dvd, entries_prism]; simp

lemma prism_iff_ball (n) (v) {g : Kq p} {c : Fin 4 → O} (h : entries g = entries 1 + q • c) :
    (prism p v)⁻¹ * g ∈ ball p (n+2) ↔
      residue p n ∘ tint O q v = residue p n ∘ c := by
  rw [irel_iff_dvd, entries_prism, h, funext_iff]
  have : q ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
  apply forall_congr'
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_add_left_eq_sub, Function.comp_apply]
  rw [residue_eq_iff, ← mul_sub, pow_add, mul_comm _ q, mul_dvd_mul_iff_left this]

lemma prism_mem_iff (hp : 3 ≤ p.val) (n : ℕ) (v w) :
    (prism p v)⁻¹ * prism p w ∈ ball p (n+2) ↔
      residue p n ∘ v = residue p n ∘ w := by
  rw [prism_iff_ball p n v (entries_prism p w)]
  refine ⟨residue_tint_inj p hp n v w, fun h => ?_⟩
  funext i; rw [Function.comp_apply, Function.comp_apply, map_tint, map_tint, h]

lemma prism_cover (hp : 3 ≤ p.val) (n : ℕ) {g : Kq p} (hg : g ∈ ball p 2) :
    ∃ v : Fin 4 → ℕ, (∀ i, v i < p.val ^ n) ∧
      (prism p (fun i => v i))⁻¹ * g ∈ ball p (n+2) := by
  rw [iball_iff_dvd] at hg
  choose c hc using hg
  have h : entries g = entries 1 + q • c := by
    funext i
    exact ((sub_eq_iff_eq_add.mp (hc i)).trans (add_comm ..))
  simp_rw [prism_iff_ball p n _ h]
  exact residue_tint_surj p hp n c

lemma scalar_ball (u : Oˣ) (hu : GL2.scalar u ∈ ball p 2) : ∃ s, iris p s = u := by
  obtain ⟨s, h⟩ := (iball_iff_dvd p 2 _).mp hu 0
  change (u : O) - 1 = q * s at h
  exact ⟨s, Units.ext ((sub_eq_iff_eq_add.mp h).trans (add_comm ..)).symm⟩

lemma prism_snoc (v : Fin 3 → ℕ) (s) :
    prism p (Fin.snoc (fun i => v i) s) = genpow p v * GL2.scalar (iris p s) := by
  rw [prism_eq_genpow p _ v (by simp)]
  rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]

lemma prism_genpow (v : Fin 3 → ℕ) :
    prism p (Fin.snoc (fun i => v i) 0) = genpow p v := by simp [prism_snoc]

lemma genpow_mem (v) : genpow p v ∈ ball p 2 := by rw [← prism_genpow]; apply prism_mem

lemma genpow_unique (hp : 3 ≤ p.val) {n : ℕ} {v w : Fin 3 → ℕ} {u : Oˣ}
    (h : (genpow p v)⁻¹ * genpow p w * GL2.scalar u ∈ ball p (n+2)) (i) :
    v i ≡ w i [MOD p.val ^ n] := by
  have hu : GL2.scalar u ∈ ball p 2 :=
    ((ball p 2).mul_mem_cancel_left
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ (genpow_mem p v)) (genpow_mem p w))).mp
      (ball_anti p (show 2 ≤ n+2 by omega) h)
  obtain ⟨s, rfl⟩ := scalar_ball p u hu
  rw [mul_assoc, ← prism_snoc, ← prism_genpow p v, prism_mem_iff p hp] at h
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa using congrFun h i.castSucc

lemma genpow_iff (hp : 3 ≤ p.val) (n : ℕ) (v w) :
    (genpow p v)⁻¹ * genpow p w ∈ ball p (n+2) ↔
      ∀ i, v i ≡ w i [MOD p.val ^ n] := by
  refine ⟨fun h => genpow_unique p hp (u := 1) (by simpa using h), fun h => ?_⟩
  rw [← prism_genpow p v, ← prism_genpow p w, prism_mem_iff p hp]
  funext i
  refine Fin.lastCases (by simp only [Function.comp_apply, Fin.snoc_last]) (fun j => ?_) i
  simp only [Function.comp_apply, Fin.snoc_castSucc, map_natCast]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (h j)

lemma genpow_cover (hp : 3 ≤ p.val) (n : ℕ) {g : Kq p} (hg : g ∈ ball p 2) :
    ∃ v : Fin 3 → ℕ, (∀ i, v i < p.val ^ n) ∧
      ∃ u, (genpow p v)⁻¹ * g * GL2.scalar u ∈ ball p (n+2) := by
  obtain ⟨v, vb, hv⟩ := prism_cover p hp n hg
  let w : Fin 3 → ℕ := fun i => v i.castSucc
  rw [prism_eq_genpow p _ w (fun i => rfl), mul_inv_rev, mul_assoc,
    ← map_inv, (GL2.scalar_commute _ _).eq] at hv
  exact ⟨w, fun i => vb _, _, hv⟩

@[simp] lemma genpow_zero : genpow p 0 = 1 := by simp [genpow]

lemma genpow_single (i : Fin 3) (k : ℕ) :
    genpow p (fun j => if j = i then k else 0) = gen p i ^ k := by
  fin_cases i <;> simp [genpow]

lemma gen_mem (i) : gen p i ∈ ball p 2 := by
  rw [← pow_one (gen p i), ← genpow_single]; apply genpow_mem

lemma genpow_ball_iff (hp : 3 ≤ p.val) (n) (v) :
    genpow p v ∈ ball p (n+2) ↔ ∀ i, p.val ^ n ∣ v i := by
  simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero, eq_comm] using genpow_iff p hp n 0 v

lemma gen_pow_mem (hp : 3 ≤ p.val) (n) (i) :
    gen p i ^ (p.val ^ n) ∈ ball p (n+2) := by
  rw [← genpow_single, genpow_ball_iff p hp]; intro j; split <;> simp

lemma genpow_cover_deep (hp : 3 ≤ p.val) (n : ℕ) {m : ℕ} {g : Kq p}
    (hg : g ∈ ball p (m+2)) :
    ∃ v : Fin 3 → ℕ, (∀ i, p.val ^ m ∣ v i) ∧
      ∃ u, (genpow p v)⁻¹ * g * GL2.scalar u ∈ ball p (n+2) := by
  obtain ⟨v, -, u, hu⟩ := genpow_cover p hp (max n m)
    (ball_anti p (show 2 ≤ m+2 by omega) hg)
  refine ⟨v, fun i => ?_, u, ball_anti p (by omega) hu⟩
  have h : (genpow p v)⁻¹ * genpow p 0 * GL2.scalar u ∈ ball p (m+2) := by
    rw [genpow_zero, mul_one, ← (ball p (m+2)).mul_mem_cancel_right hg,
      mul_assoc, (GL2.scalar_commute _ _).eq, ← mul_assoc]
    exact ball_anti p (by omega) hu
  rw [Nat.dvd_iff_mod_eq_zero]
  simpa [Nat.ModEq] using genpow_unique p hp h i

end OAI.NumberTheory.RankCircuits.XL.Iw
