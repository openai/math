module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Batch

/-!
# Atkin-Lehner shift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

namespace GL2

variable {R : Type*} [CommRing R]

lemma turn_inv :
    (turn : GL2 R)⁻¹ = ⟨0,1,-1,0,by simp⟩ := by
  symm
  apply eq_inv_of_mul_eq_one_left
  ext <;> simp

end GL2

variable (q : Primes) (n : ℕ)

namespace Hecke

@[simp] lemma w_a : (w q n).a = 0 := by simp [w, GL2.turn_inv, -map_pow]
@[simp] lemma w_b : (w q n).b = 1 := by simp [w, GL2.turn_inv, -map_pow]
@[simp] lemma w_c : (w q n).c = -((q.val : ℚ_[q]) ^ n) := by simp [w, GL2.turn_inv, -map_pow]
@[simp] lemma w_d : (w q n).d = 0 := by simp [w, GL2.turn_inv, -map_pow]

lemma w_sq :
    w q n * w q n = GL2.scalar (-(uniformizer q ^ n)) := by
  ext <;> simp

lemma conjugate_w_exists (k : Kq q) (h : k ∈ flag q n) :
    ∃ k' ∈ flag q n, kin q k * w q n = w q n * kin q k' := by
  rw [mem_flag, residue_eq_zero_iff] at h
  obtain ⟨c,e⟩ := h
  let k' : Kq q :=
    ⟨k.d, -c, -((q.val : ℤ_[q]) ^ n * k.b), k.a, by
      convert k.unit using 1
      rw [e]
      ring⟩
  refine ⟨k', ?_, ?_⟩
  · rw [mem_flag, residue_eq_zero_iff]
    exact dvd_neg.mpr (dvd_mul_right ..)
  · ext <;> simp [k',e,mul_comm]


end Hecke

lemma Wq_sq :
    Wq q n * Wq q n =
      (Zq q ^ n) * hereK q (GL2.scalar (-1)) := by
  rw [Wq, ← map_mul, Hecke.w_sq, Zq, ← map_pow,
    ← hereG_kin, ← map_mul, kin_scalar, ← map_pow, ← map_mul]
  congr 2
  ext
  simp

lemma Wq_sq_center : Wq q n * Wq q n ∈ Subgroup.center GA := by
  rw [Wq, ← map_mul, Hecke.w_sq]
  exact hereG_mem_center _ (GL2.scalar_mem_center _)

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X] {x : X} {q n}

lemma Stable.W (h : Stable q (flag q n) x) :
    Stable q (flag q n) (Wq q n • x) := by
  intro k hk
  obtain ⟨k',hk',e⟩ := Hecke.conjugate_w_exists q n k hk
  rw [Wq, ← hereG_kin, ← mul_smul, ← map_mul, e, map_mul, mul_smul,
    hereG_kin, h k' hk']

lemma Stable.W_W (h : Stable q (flag q n) x) :
    Wq q n • Wq q n • x = (Zq q ^ n) • x := by
  rw [← mul_smul, Wq_sq, mul_smul, h _ (scalar_mem_flag ..)]

lemma New.W (h : New q n x) : New q n (Wq q n • x) where
  stable := h.stable.W
  left := h.right
  right := by
    have c := Subgroup.mem_center_iff.mp (Wq_sq_center q n)
    rw [← mul_smul, Lower, Batch.commute_shift _ _ (fun _ => (c _).symm),
      ← Lower, h.left, smul_zero]

lemma Fixed.W {L : Level} (h : Fixed L x) (e : L q = flag q n) :
    Fixed L (Wq q n • x) := by
  intro p
  rcases eq_or_ne p q with rfl|ne
  · rw [e]
    exact ((h p).mono e.ge).W
  exact (h p).away ne _

end OAI.NumberTheory.RankCircuits.XL.Auto
