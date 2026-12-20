module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Canyons
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Falls
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

namespace Model
open Auto.GL2

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)
variable {x : M}

/-! Special (new exponent one): quadratic relation and Mazur kernel. -/

lemma detect_iw (hx : Stable q (flag q 1) x) (hj : x ∈ a.J) (e : a.d x = 0) : x = 0 := by
  apply a.d_detect x hj
  intro k
  rw [← hereG_kin]
  exact (a.arc hj).iw (sample_flag _ hx) (by rw [sample_one, e]) k

variable [SMulCommClass GA GQ M]

lemma special (h : New q 1 x) (hj : x ∈ a.J) :
    loc q (frob q) • x - q.val • Up q x = 0 := by
  rw [h.up_one, smul_neg, sub_neg_eq_add]
  apply a.detect_iw ((h.stable.smul _).add (h.W.stable.smul _))
    (a.J.add_mem (a.j_loc hj _) (a.J.nsmul_mem (a.j_shift hj _) _))
  rw [map_add, map_nsmul, a.d_f h.stable hj, neg_add_cancel]

lemma special_of_missing (m : ℕ)
    (hx : x ∈ Alt q M) (h : New q 1 x) (e : m • a.r x = 0) :
    (q.val * m) • (loc q (frob q) • x - q.val • Up q x) = 0 := by
  have hj : (q.val * m) • x ∈ a.J := by
    rw [mul_smul]
    exact a.modal (a.C.nsmul_mem (a.differences hx) _)
      (sample_iw_vanish (h.smul _) (by rw [map_nsmul, e]) (a.r_fixed _))
  rw [smul_sub, ← smul_comm (loc q _), smul_comm (q.val * _) q.val, ← Up_smul]
  exact a.special (h.smul _) hj

lemma mazur (hx : x ∈ Alt q M) (h : New q 1 x) (z : a.lower x = 0) :
    (q.val * a.b) • (loc q (frob q) • x - q.val • Up q x) = 0 := by
  apply a.special_of_missing a.b hx h
  rw [← a.match_lower _ ⟨hx, h.stable⟩, z, map_zero]

lemma quadratic (hx : x ∈ Alt q M) (h : New q 1 x) :
    let y := loc q (frob q) • x - Up q x
    (q.val * a.b) • (loc q (frob q) • y - q.val • Up q y) = 0 := by
  dsimp only
  apply a.special_of_missing
  · rw [h.up_one, sub_neg_eq_add]
    exact (Alt q M).add_mem (Alt.localGal hx _) (Alt.shift hx _)
  · rw [h.up_one, sub_neg_eq_add]
    exact (h.smul _).add h.W
  · rw [map_sub, a.r_up h.stable, sub_self, smul_zero]
