/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Cargo
public import OAI.NumberTheory.RankCircuits.Freeze.Dock
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square

set_option synthInstance.maxSize 4096

variable {E : Env} {z : Archive}

/-- Pilot cheap through all requested slots, a unit at test primes. -/
structure Clearance (U : z.main.branch) : Prop where
  price : z.main.priceB U ≺ z.main.d.v
  full : ∀ σ, NF.Full (U σ)
  unit : ∀ {p}, TestPrime z.E p → ∀ σ, z.k.UnitAt p (U σ)

namespace Clearance
variable {U V : z.main.branch} (h : Clearance U) (g : Clearance V)

theorem ready (h : Clearance U) : z.main.ReadyPilot U := ⟨by trop [h.price], h.full⟩

theorem cheap (h : Clearance U) : z.main.CheapB U := h.ready.cheap

private theorem integral_pair {k : NF} {I : Obj} [f : HFinite I] {A B : k.mat I I} {p}
    (a : k.IntegralAt p A) (b : k.IntegralAt p B) : k.IntegralAt p (A*B) := by
  standardize with f a b
  let := Fintype.ofFinite I
  intro v i j
  rw [Matrix.mul_apply,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro l _
  rw [map_mul,norm_mul]
  exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (a v _ _) (norm_nonneg _) (b v _ _)

private theorem unit_pair {k : NF} {I : Obj} [HFinite I] {A B : k.mat I I} {p}
    (a : k.UnitAt p A) (b : k.UnitAt p B) : k.UnitAt p (A*B) := by
  have f := a.1.prod_facts b.1
  exact ⟨f.1,integral_pair a.2.1 b.2.1,f.2 ▸ integral_pair b.2.2 a.2.2⟩

include h g in
theorem mul : Clearance (U*V) := by
  have e (σ) : (U*V) σ = U σ * V σ := by standardize; rfl
  refine ⟨by trop [h.price,g.price],
    fun σ => e σ ▸ ((h.full σ).prod_facts (g.full σ)).1,
    fun t σ => ?_⟩
  rw [e]
  exact unit_pair (h.unit t σ) (g.unit t σ)

open HX
include h g in
theorem pilot_mul {s} (hs : z.main.Live s) :
    z.main.pilot s (U*V) = z.main.pilot s U * z.main.pilot s V := by
  apply Obj.Iso.hom_injective
  rw [Obj.Iso.hom_mul,z.main.pilot_hom hs h.ready,z.main.pilot_hom hs g.ready,
    z.main.pilot_hom hs (h.mul g).ready,z.main.br_mul hs h.cheap g.cheap]
  rfl

end Clearance

theorem Safe.clearance (T : Torch z) {u : Swarm z} (h : Safe u) :
    Clearance (T.branch u) where
  price := by trop [Signal.price T h]
  full := Signal.full T h
  unit hp σ := by
    have c := h.cooled hp
    have e : T.branch u⁻¹ * T.branch u = 1 := by
      rw [T.branch_comm,← T.branch_mul,c.mul_inv,T.branch_one]
    refine .linv ?_ (c.integral T hp σ) (c.inv.integral T hp σ)
    standardize with e
    exact congrFun e σ

/-- Branchwise permutation. -/
def PMBranch (U : z.main.branch) : Prop :=
  ∀ σ, ∃ f, U σ = z.k.pm f

namespace PMBranch
variable {U : z.main.branch} (h : PMBranch U)
include h

theorem ok : z.main.OkB U := fun σ => by
  obtain ⟨f,e⟩ := h σ; rw [e]; exact z.k.ok_pm _

theorem height : z.main.htB U ≤ 0 := by
  have l (σ) : NF.ht (U σ) = 0 := by obtain ⟨f,e⟩ := h σ; rw [e]; exact z.k.ht_pm _
  unfold Params.htB
  apply div_nonpos_of_nonpos_of_nonneg _ (by trop)
  standardize with l
  exact ciSup_le fun _ => (l _).le

omit h in
private theorem pm_integral {k : NF} {I : Obj} {p} (f : HPerm I) :
    k.IntegralAt p (k.pm f) := by
  standardize
  intro _ _ _
  rw [Matrix.of_apply]
  split <;> simp

theorem clearance : Clearance U where
  price := by trop [z.main.priceB_le h.ok,h.height]
  full σ := by obtain ⟨f,e⟩ := h σ; rw [e]; exact z.k.full_pm _
  unit _ σ := by
    obtain ⟨f,e⟩ := h σ; rw [e]
    exact .linv (by rw [← NF.pm_mul,inv_mul_cancel,NF.pm_one])
      (pm_integral f) (pm_integral f⁻¹)

open HX
variable [PlaceAPI]

theorem freight {s : Slot} (hs : s.Mod z.main.u) :
    z.main.Freight s (z.main.pilot s U).hom (z.main.frostFee s) := by
  rw [z.main.pilot_hom (by trop) h.clearance.ready]
  simpa using Station.Freight.br hs h.ok le_rfl (by trop) (.of_le h.height)

end PMBranch
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
