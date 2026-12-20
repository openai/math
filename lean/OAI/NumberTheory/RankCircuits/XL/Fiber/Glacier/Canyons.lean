module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Model
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Runoff
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Samples
public import OAI.NumberTheory.RankCircuits.XL.North.Eddy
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

/-!
Sample through residue or edge read. Deduce the high-exponent bound.
-/

lemma r_fixed (x : M) : NFixed (sample q a.r x) := by
  intro z g
  rw [sample, map_mul, mul_smul, a.r_upper]; rfl

lemma arc (hx : x ∈ a.J) : Arc (sample q a.d x) where
  skew g := by simp only [sample, map_mul, mul_smul, a.d_turn _ (a.j_shift hx _)]
  split z w e g := by
    simp only [sample, map_mul, mul_smul]
    exact a.d_manin _ (a.j_shift hx _) z w e

lemma modal {m : ℕ} (hx : x ∈ a.C)
    (e : ∀ k, m • sample q a.r x (kin q k) = 0) :
    m • x ∈ a.J := by
  refine a.r_detect _ (a.C.nsmul_mem hx _) ?_
  intro k
  rw [smul_comm, map_nsmul, ← hereG_kin]
  exact e k

lemma null {m : ℕ} (hx : x ∈ a.J)
    (e : ∀ k, m • sample q a.d x (kin q k) = 0) :
    m • x = 0 := by
  refine a.d_detect _ (a.J.nsmul_mem hx _) ?_
  intro k
  rw [smul_comm, map_nsmul, ← hereG_kin]
  exact e k

variable [SMulCommClass GA GQ M]

lemma r_balanced (hx : Inert q x) : Balanced (sample q a.r x) := by
  intro z g
  obtain ⟨t, ht, rfl⟩ := cycl_onto_inertia q z
  unfold sample
  rw [map_mul, hereG_kin, mul_smul, ← a.r_double (hereG q g • x) t ht,
      double, hx.shift _ _ ht, mirror]

lemma d_balanced (hx : Inert q x) (hj : x ∈ a.J) : Balanced (sample q a.d x) := by
  intro z g
  obtain ⟨t, ht, rfl⟩ := cycl_onto_inertia q z
  unfold sample
  rw [map_mul, hereG_kin, mul_smul, ← a.d_double _ (a.j_shift hj _) t ht,
      double, hx.shift _ _ ht, mirror]

include a in
lemma high {n : ℕ} (hn : 2 ≤ n) (hx : x ∈ Alt q M) (h : New q n x) :
    slip q ^ 2 • x = 0 := by
  have hj := a.modal (a.differences hx)
    ((sample_deep h hn (a.r_balanced (Alt.inert hx))).slip_zero (Or.inl (a.r_fixed x)))
  have bd := a.d_balanced (Alt.inert ((Alt q M).nsmul_mem hx _)) hj
  rw [sq, mul_smul]
  exact a.null hj ((sample_deep (h.smul _) hn bd).slip_zero (Or.inr (a.arc hj)))
