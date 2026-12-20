module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Box
public import OAI.NumberTheory.RankCircuits.XL.Cross.Color
public import OAI.NumberTheory.RankCircuits.XL.Classic.Atlas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Classic
open Nat (Primes)

variable {B : ℕ} {q : Primes} {M N : Mat ℤ}

def Clean (B : ℕ) (M : Mat ℤ) : Prop :=
  ∀ q : Primes, q.val ≤ B → IsUnit (M.det : ℤ_[q])

theorem Box.clean (A : Box) :
    Clean B A.mat ↔ Rough B A.det := by
  simp only [Clean, Box.det_mat, Int.cast_natCast, padic_isUnit_natCast,
    Rough, ← not_le]
  exact forall_congr' fun _ => ⟨fun h b a => h a b, fun h b a => h a b⟩

theorem Clean.mul (hm : Clean B M) (hn : Clean B N) : Clean B (M * N) := by
  intro q hq
  rw [Matrix.det_mul, Int.cast_mul]
  exact (hm q hq).mul (hn q hq)

theorem clean_scalar {u : ℕ} (hu : Rough B u) :
    Clean B (u • (1 : Mat ℤ)) := by
  intro q hq
  have h := (padic_isUnit_natCast q u).mpr (fun d => not_lt_of_ge hq (hu q d))
  rw [Matrix.det_smul_of_tower, Matrix.det_one]
  simpa using h.pow 2

open scoped Classical in
def clippedRaw (B : ℕ) (M : Mat ℤ) : KA :=
  fun q => if h : Clean B M ∧ q.val ≤ B then stamp _ M (h.1 q h.2) else 1

def clipped (B : ℕ) (M : Mat ℤ) : KA :=
  curtain clippedRaw B M

theorem clipped_small (h : Clean B M) (hq : q.val ≤ B) :
    (clipped B M q).mat = ink ℤ_[q] M := by
  rw [clipped, curtain_eq]
  simp [clippedRaw, h, hq]

theorem clipped_large (M : Mat ℤ) (hq : B < q.val) :
    clipped B M q = 1 := by
  rw [clipped, curtain_eq]
  simp [clippedRaw, not_le_of_gt hq]

theorem clipped_mul (hm : Clean B M) (hn : Clean B N) :
    clipped B (M * N) = clipped B M * clipped B N := by
  funext q
  rw [Pi.mul_apply]
  rcases le_or_gt q.val B with hq|hq
  · apply GL2.mat_injective
    rw [map_mul GL2.mat, clipped_small (hm.mul hn) hq, clipped_small hm hq, clipped_small hn hq, map_mul]
  · rw [clipped_large _ hq, clipped_large _ hq, clipped_large _ hq, one_mul]

theorem clipped_central {u : ℕ} (hu : Rough B u) :
    clipped B (u • (1 : Mat ℤ)) ∈ Subgroup.center KA := by
  rw [KA.mem_center]
  intro q
  rcases le_or_gt q.val B with hq|hq
  · rw [Subgroup.mem_center_iff]
    intro k
    apply GL2.mat_injective
    rw [map_mul GL2.mat, map_mul GL2.mat, clipped_small (clean_scalar hu) hq, map_nsmul, map_one,
        mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  · rw [clipped_large _ hq]
    exact Subgroup.one_mem _

theorem evG_clipped (A : Box) (h : Clean B A.mat) (hq : q.val ≤ B) :
    evG q (ig (clipped B A.mat)) = evG q (irat A.q) := by
  apply GL2.mat_injective
  rw [evG_ig, evG_irat]
  simp [kin, qrat, GL2.mat_map, clipped_small h hq]
  exact (map_ink _ (Rat.castHom ℚ_[q])).symm

theorem hue_clipped (A : Box) (h : Clean B A.mat) (hq : q.val ≤ B)
    (k : KA) (x : P) :
    hue q (ig (clipped B A.mat * k)) (A.q • x) = hue q (ig k) x := by
  rw [map_mul, ← hue_map q A.q (ig k) x]
  exact hue_dep q (by rw [map_mul, map_mul, evG_clipped A h hq]) _

/-! ## Congruences -/

variable {L : ℕ}

theorem ink_mono {l : ℕ} (d : l ∣ L)
    (e : ink (ZMod L) M = ink (ZMod L) N) :
    ink (ZMod l) M = ink (ZMod l) N := by
  rw [← map_ink _ (ZMod.castHom d (ZMod l)), e, map_ink]

theorem Clean.congr (hm : Clean B M) (hd : ∀ q : Primes, q.val ≤ B → q.val ∣ L)
    (e : ink (ZMod L) M = ink (ZMod L) N) :
    Clean B N := by
  intro q hq
  have ed := congrArg Matrix.det (ink_mono (hd q hq) e)
  rw [det_ink, det_ink] at ed
  simpa [padic_isUnit, ed] using hm q hq

theorem clipped_congr (hm : Clean B M) (hn : Clean B N)
    (e : ink (ZMod L) M = ink (ZMod L) N) (k : KA) :
    (clipped B M * k)⁻¹ * (clipped B N * k) ∈ (Level.full L).ka := by
  rw [Level.mem_ka]
  intro q
  rw [Level.full_apply, mem_ball, Pi.mul_apply, Pi.inv_apply, Pi.mul_apply, Pi.mul_apply,
    map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, mul_left_inj]
  rcases le_or_gt q.val B with hq|hq
  · apply GL2.mat_injective
    rw [Kq.res, GL2.mat_map, GL2.mat_map, clipped_small hm hq, clipped_small hn hq, map_ink, map_ink]
    exact ink_mono (Nat.ordProj_dvd L q.val) e
  · rw [clipped_large _ hq, clipped_large _ hq]

end OAI.NumberTheory.RankCircuits.XL.Cross
