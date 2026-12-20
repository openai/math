module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Falls
public import OAI.NumberTheory.RankCircuits.XL.North.Eddy
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

lemma wild_mirror {q : Primes} {t} (ht : t ∈ wild q) :
    mirror q t ∈ ball q 1 := by
  simp [mem_ball_entries, mirror]
  rw [← map_one (residue q 1), residue_eq_iff, pow_one, ← toZMod_eq_zero, map_sub,
      ← cycl₁_val, cycl₁_wild q ht, map_one, Units.val_one, sub_self]

namespace Model

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)
variable {x : M}

variable [SMulCommClass GA GQ M]
variable {t : GLoc q}

/-! Wild inertia at principal level one, via the residue-edge filtration. -/

lemma spill_k (ht : t ∈ North.wild q) (hx : Stable q (ball q 1) x) (k) :
    hereK q k • spill q t x = double q t (hereK q k • x) - hereK q k • x := by
  rw [spill, double, smul_sub, smul_comm, smul_comm (hereK q (mirror q t)),
      stable_k hx k _ (wild_mirror ht)]

lemma spill_mem (ht : t ∈ North.wild q) (hx : Stable q (ball q 1) x) :
    spill q t x ∈ a.J := by
  refine a.r_detect _ (a.wild t ht _ hx) ?_
  intro k
  rw [spill_k ht hx, map_sub, a.r_double _ t (wild_le_inertia q ht), sub_self]

lemma spill_j (ht : t ∈ North.wild q) (hx : Stable q (ball q 1) x)
    (hj : x ∈ a.J) :
    spill q t x = 0 := by
  refine a.d_detect _ (a.spill_mem ht hx) ?_
  intro k
  rw [spill_k ht hx, map_sub, a.d_double _ (a.j_shift hj _) t (wild_le_inertia q ht), sub_self]

include a in
lemma wild_bound (ht : t ∈ North.wild q) (hx : Stable q (ball q 1) x) :
    spill q t (spill q t x) = 0 :=
  a.spill_j ht ((hx.smul _).sub hx) (a.spill_mem ht hx)
