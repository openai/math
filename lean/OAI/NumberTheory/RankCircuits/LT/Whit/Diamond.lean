module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Mark

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse.Royal
open Outer

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

variable {p : Primes}

lemma regal_post (v : Spot ℚ (some p)) (z : v.Fˣ) (hz : ‖z.val‖ = 1) :
    Regal (v.place.postU z) := by
  refine ⟨readU_skip (not_zen v).symm _, ?_⟩
  intro q w
  obtain rfl|ne := eq_or_ne q p
  · rwa [Subsingleton.elim w v, readU_hit]
  rw [readU_skip (fun e => ne (Option.some.inj (congrArg Place.row e)))]
  simp

lemma factor {R : Type} [CommRing R] (g : GL2 R) (d : g.d = 1) :
    g = upper g.b * diagA (det g) * lower g.c := by
  apply GL2.ext <;> simp [d, val_det]

variable (h : Royal S ω t f)
include h

lemma tolerance (hp : p ∉ S) :
    ∃ n : ℕ, 0 < n ∧ p.val ∣ n ∧
      ∀ (v : Spot ℚ (some p)) (g), g ∈ v.ballG → g.d = 1 → ‖g.c‖ ≤ ‖(n : v.F)‖ →
        ∀ x, f (x * v.place.postG g) = f x := by
  let v : Spot ℚ (some p) := default
  obtain ⟨ε, pos, lo⟩ := Metric.eventually_nhds_iff.mp (h.low p hp v)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos v.norm_p_lt_one
  refine ⟨p.val^n*p.val, mul_pos (pow_pos p.prop.pos _) p.prop.pos, dvd_mul_left _ _, ?_⟩
  intro w
  rw [Subsingleton.elim w v]
  intro g hg d c x
  have close : dist g.c 0 < ε := by
    rw [dist_zero_right]
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow] at c
    exact (c.trans (mul_le_of_le_one_right (by positivity) v.norm_p_lt_one.le)).trans_lt hn
  obtain ⟨_, hb, _, _, unit⟩ := Spot.mem_ballG.mp hg
  rw [factor g d, map_mul, map_mul, ← mul_assoc, lo close,
    ← mul_assoc, Place.postG_diagA, h.unit _ (regal_post v _ unit), h.up p hp v _ hb]

omit h in
private lemma map_ball (v : Spot ℚ (some p)) (G : GL2 ℤ) (hd : det G = 1) :
    GL2.map (Int.castRingHom v.F) G ∈ v.ballG := by
  simp [Spot.mem_ballG, hd, IsUltrametricDist.norm_intCast_le_one]

omit h in
private lemma bound (v : Spot ℚ (some p)) (n : ℕ) (z : ℤ) (d : (n:ℤ) ∣ z) :
    ‖(z : v.F)‖ ≤ ‖(n : v.F)‖ := by
  obtain ⟨k, rfl⟩ := d
  rw [Int.cast_mul, Int.cast_natCast, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one ..)

private lemma fieldwise (y) (arch : zen.place.readG y = 1)
    (finite : ∀ (p) (v : Spot ℚ (some p)) x, f (x * v.place.postG (v.place.readG y)) = f x) :
    ∀ x, f (x*y) = f x := by
  refine (Ade.placeG ℚ).bloom ∅ y (fun y => ∀ x, f (x*y) = f x) (by simp) ?_ ?_
  · intro v _ z _ hz x
    rw [← mul_assoc, hz]
    rcases v with ⟨_|p, v⟩
    · rw [Subsingleton.elim v zen]
      change f (x * zen.place.postG (zen.place.readG y)) = _
      rw [arch, map_one, mul_one]
    exact finite p v x
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_eq (h.continuous.comp (by fun_prop)) continuous_const)

omit h in
private lemma not_dvd (G : GL2 ℤ) (hd : det G = 1) (p : Primes)
    (c : (p.val:ℤ) ∣ G.c) : ¬ (p.val:ℤ) ∣ G.d := by
  intro d
  have u := dvd_sub (dvd_mul_of_dvd_right d G.a) (dvd_mul_of_dvd_right c G.b)
  rw [← val_det, hd] at u
  exact p.prop.not_dvd_one (Int.ofNat_dvd.mp u)

lemma diamond (stamp : Stamp S ω) (hs : S ∈ cofinite) :
    ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧
      ∀ G : GL2 ℤ, det G = 1 → (M:ℤ) ∣ G.c →
        ∀ g, f (crown (GL2.map (Int.castRingHom ℝ) G * g)) = tri G.d * f (crown g) := by
  have : Fintype (↥(Sᶜ)) := Set.Finite.fintype hs
  choose n pos mult tol using fun p : ↥(Sᶜ) => h.tolerance p.property
  let M := 3 * ∏ p, n p
  refine ⟨M, mul_pos (by decide) (Finset.prod_pos (fun _ _ => pos _)), dvd_mul_right _ _, ?_⟩
  intro G hd c g
  have close (p) : (n p : ℤ) ∣ G.c :=
    (Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem n (Finset.mem_univ p)) _)).trans c
  have d0 : G.d ≠ 0 := fun e =>
    not_dvd G hd triPrime ((Int.ofNat_dvd.mpr (dvd_mul_right 3 _)).trans c) (by rw [e]; simp)
  have dk (p : Primes) (d : (p.val:ℤ) ∣ G.d) : p ∈ S := by
    by_contra hp
    exact not_dvd G hd p ((Int.ofNat_dvd.mpr (mult ⟨p, hp⟩)).trans (close ⟨p, hp⟩)) d
  obtain ⟨z, reg, mark, rz⟩ := stamp.marker G.d d0 dk
  let a := crown (GL2.map (Int.castRingHom ℝ) G * g)
  let q := GL2.map Ade.diag (GL2.map (Int.castRingHom ℚ) G)
  let y := a⁻¹ * (q * crown g) * (scalar z)⁻¹
  suffices f (a*y) = f a by
    rw [← this]
    have e : a*y*scalar z = q*crown g := by simp [y, mul_assoc]
    rw [← h.rational (GL2.map (Int.castRingHom ℚ) G) (crown g)]
    change _ = _ * f (q * _)
    rw [← e, h.center, ← mul_assoc _ (ω z), mul_comm _ (ω z), mark, one_mul]
  have qr (v : Place ℚ) : v.readG q = GL2.map (Int.castRingHom v.F) G := by
    apply GL2.ext <;> simp [Place.readG, q]
  have sr (v : Place ℚ) : v.readG (scalar z) = scalar (v.readU z) := map_scalar _ _
  apply h.fieldwise
  · have same : zen.place.readG a =
        GL2.map (Int.castRingHom zen.F) G * zen.place.readG (crown g) := by
      unfold a
      rw [map_mul, map_mul]
      simp only [crown, MonoidHom.comp_apply, Place.readG_postG]
      congr 1
      apply GL2.ext <;> simp
    unfold y
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, same, qr, sr, reg.1]
    simp
  · intro p v x
    have trivial (g) : v.place.readG (crown g) = 1 := crown_root _ _ (by simp [sky])
    have ya :
        v.place.readG y = GL2.map (Int.castRingHom v.F) G * scalar (v.place.readU z)⁻¹ := by
      unfold y a
      rw [map_mul, map_mul, map_mul _ q, map_inv, map_inv, trivial, trivial, qr, sr, map_inv, inv_one,
        one_mul, mul_one]
    have unit : ‖((v.place.readU z)⁻¹).val‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, reg.2, inv_one]
    have ball : v.place.readG y ∈ v.ballG :=
      ya.symm ▸ mul_mem (map_ball v _ hd) (Spot.scalar_mem_ballG.mpr unit)
    by_cases hp : p ∈ S
    · exact (v.eK_act_fixed h.continuous).mp (h.sph p hp v) x _ ball
    refine tol ⟨p, hp⟩ v _ ball ?_ ?_ x
    · rw [ya, mul_d, scalar_b, mul_zero, zero_add, scalar_d, map_d, Int.coe_castRingHom]
      dsimp only
      rw [← rz p hp v, Units.mul_inv]
    · rw [ya, mul_c, scalar_c, mul_zero, add_zero, scalar_a, map_c, norm_mul, unit, mul_one]
      exact bound v _ _ (close _)
