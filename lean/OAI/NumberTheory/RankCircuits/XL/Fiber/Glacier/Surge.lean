module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Sound
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Runoff
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Backwash
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Auto.GL2

variable {q : Primes}
variable {W : Type} [AddCommGroup W] [DistribMulAction Link W]
variable [DistribMulAction QG W] [DistribMulAction GQ (Sect W)]
variable {x : Sect W} {g : GA}
variable {R C J : AddSubgroup W} {b : ℕ} {w : W}
variable (h : Shelf q R C b)

/-! Cartier consequences on sections. -/

namespace Shelf

variable (s : Sound W)
include h s

lemma spherical (hx : Stable q det.ker x) :
    b • x ∈ field C :=
  h.anchor.read s fun _ hg => h.plain _ (s.held_top hg hx)

lemma alt : Alt q (Sect W) ≤ field C := by
  intro x hx
  refine Alt.induction (P := fun x => x ∈ field C) hx ?_
    (field C).zero_mem (fun _ _ => (field C).add_mem) (fun _ => (field C).neg_mem)
  intro u hu d x hi
  refine h.anchor.read s fun g hg => ?_
  have d' (l) : (evG l (g * u * g⁻¹)).det = 1 := by simp [d]
  let a : Link := ⟨g * u * g⁻¹, 1, by rw [dpos_one d', map_one]⟩
  have e : g * u = a.ga * g := (inv_mul_cancel_right _ _).symm
  rw [Sect.sub_apply, Sect.shift_apply, e, s.carry a rfl]
  exact h.differences _ (s.bound hg hi) a rfl (by simp [a, hu]) d'

lemma surge [SMulCommClass GA GQ (Sect W)] (t) (ht : t ∈ North.wild q)
    (hx : Stable q (ball q 1) x) :
    spill q t x ∈ field C := by
  have e : loc q t • x = double q t x := by
    rw [double, smul_comm, hx _ (wild_mirror ht)]
  refine h.anchor.read s fun g hg => ?_
  rw [spill, Sect.sub_apply, e, s.at_double hg _ t (wild_le_inertia q ht)]
  exact h.wild _ (s.held hg hx) t ht

lemma band :
    ∃ k : Kq q, orderOf (GL2.map PadicInt.toZMod k) = q.val ^ 2 - 1 ∧
      ∀ x : Sect W, Stable q (ball q 1) x →
        echoTame q k (q.val + 1) x ∈ field C := by
  obtain ⟨k, e, ord, see⟩ := h.torus
  refine ⟨k, ord, fun x hx => h.anchor.read s fun g hg => ?_⟩
  rw [s.echo hg x k e]
  exact see _ (s.held hg hx)
