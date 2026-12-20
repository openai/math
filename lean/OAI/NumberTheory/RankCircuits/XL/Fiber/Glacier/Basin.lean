module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Case
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Islands
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Rifts
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Backwash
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

variable [SMulCommClass GA GQ M]

include a in
/-- All local tests, with combined tolerance. -/
theorem limits : ∃ b, Case q M b := by
  let b := (q.val * a.b) * (slip q ^ 2 * crack q)
  have qm : q.val * a.b ∣ b := dvd_mul_right _ _
  have m : a.b ∣ b := (dvd_mul_left _ _).trans qm
  have deep : slip q ^ 2 ∣ b := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have tame : crack q ∣ b := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact ⟨b, {
    pos := Nat.mul_pos (Nat.mul_pos q.property.pos a.pos)
      (Nat.mul_pos (pow_pos (slip_pos q) _) (crack_pos q))
    unram _ ht _ hx := annihilate m (a.unram ht hx)
    es _ hx := annihilate m (a.es hx)
    high _ hn _ hx h := annihilate deep (a.high hn hx h)
    quadratic _ hx h := annihilate qm (a.quadratic hx h)
    mazur := ⟨a.lower, a.runoff, fun _ hx h e => annihilate qm (a.mazur hx h e)⟩
    wild _ ht _ hx := a.wild_bound ht hx
    dl := ⟨a.band, a.band_order, fun _ hx h => annihilate tame (a.dl hx h)⟩
  }⟩
