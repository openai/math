module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Route
import OAI.Algebra.Order.MultiplicationBounds

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Bin

def ψ : AddChar (Bin K s) ℂ :=
  Ade.ψ.compAddMonoidHom send.toAddMonoidHom

lemma ψ_def (x : Bin K s) : ψ x = Ade.ψ (send x) := by rfl

@[fun_prop] lemma continuous_ψ : Continuous (ψ (K := K) (s := s)) :=
  Ade.continuous_ψ.comp continuous_send

lemma norm_ψ (x : Bin K s) : ‖ψ x‖ = 1 := Ade.norm_ψ _

lemma character_sum {I M : Type*} [AddCommMonoid M] (χ : AddChar M ℂ)
    (u : Finset I) (f : I → M) : χ (∑ i ∈ u, f i) = ∏ i ∈ u, χ (f i) := by
  classical
  induction u using Finset.induction_on <;> simp_all [AddChar.map_add_eq_mul]

lemma ψ_rows (x : Bin K s) : ψ x = ∏ p : s, B.ψ (atRow p x) := by
  simp [ψ_def, send_rw, character_sum, Ade.ψ_send]

lemma ψ_small {x : Bin K s} (h : ‖x‖ ≤ 1) : ψ x = 1 := by
  rw [ψ_rows]
  exact Finset.prod_eq_one fun p _ =>
    B.ψ_of_norm_le_one ((norm_le _ zero_le_one).mp h p)

lemma row_bound {u : Set (Bin K s)} (hu : u ∈ 𝓝 0)
    (p : s) (v : Spot K (some p.1)) :
    ∃ C, ∀ x : Bin K s, (∀ y ∈ u, ψ (x*y) = 1) → ‖v.read (atRow p x)‖ ≤ C := by
  let w := v.place
  have ht := ((continuous_read s (K := K)).comp w.continuous_send).tendsto 0
  simp only [Function.comp_apply, map_zero] at ht
  obtain ⟨C,hC⟩ := v.bounded_dual (ht hu)
  refine ⟨C, fun x h => ?_⟩
  rw [← send_some]
  change ‖w.read (send x)‖ ≤ C
  refine hC _ fun y hy => ?_
  change w.ψ (w.read (send x) * y) = 1
  have e : w.send (w.read (send x) * y) = w.send y * send x :=
    Ade.ext_place fun z => by
      by_cases hz : z = w
      · subst z; simp [mul_comm]
      · simp [Place.read_send_of_ne hz]
  rw [← w.ψ_send, e, mul_send, ← ψ_def, mul_comm]
  exact h _ hy

lemma bound {u : Set (Bin K s)} (hu : u ∈ 𝓝 0) :
    ∃ C, ∀ x : Bin K s, (∀ y ∈ u, ψ (x*y) = 1) → ‖x‖ ≤ C := by
  have h : ∀ᶠ C in atTop, ∀ (p : s) (v : Spot K (some p.1)) (x : Bin K s),
      (∀ y ∈ u, ψ (x*y) = 1) → ‖v.read (atRow p x)‖ ≤ C := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun v => ?_
    obtain ⟨C,hC⟩ := row_bound hu p v
    exact (eventually_ge_atTop C).mono fun _ h x hx => (hC x hx).trans h
  obtain ⟨C,hC,hpos⟩ := (h.and (eventually_ge_atTop 0)).exists
  exact ⟨C, fun x hx => (norm_le x hpos).mpr fun p =>
    B.norm_le_spots.mpr fun v => hC p v x hx⟩

def unitBall : AddSubgroup (Bin K s) where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro a b ha hb
    apply (norm_le _ zero_le_one).mpr
    intro p
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((norm_le _ zero_le_one).mp ha p) ((norm_le _ zero_le_one).mp hb p))

def polar (a : AddSubgroup (Bin K s)) : AddSubgroup (Bin K s) where
  carrier := {x | ∀ y ∈ a, ψ (x*y) = 1}
  zero_mem' := by simp
  neg_mem' hx y hy := by
    rw [neg_mul, AddChar.map_neg_eq_inv, hx y hy, inv_one]
  add_mem' hx hz y hy := by
    rw [add_mul, AddChar.map_add_eq_mul, hx y hy, hz y hy, one_mul]

end Bin

structure Thick {M : Type*} [AddGroup M] [TopologicalSpace M]
    (a : AddSubgroup M) : Prop where
  nhd : (a : Set M) ∈ 𝓝 0
  compact : IsCompact (a : Set M)

/-- Weft lattice for upper-right entry; warp lattice for the other three. -/
structure Carpet (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes) where
  warp : AddSubgroup (Bin K s)
  weft : AddSubgroup (Bin K s)
  thickWarp : Thick warp
  thickWeft : Thick weft
  dual (x : Bin K s) : x ∈ warp ↔ ∀ y ∈ weft, Bin.ψ (x*y) = 1

lemma carpet_exists (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    Nonempty (Carpet K s) := by
  let b : AddSubgroup (Bin K s) := Bin.unitBall
  have eq : (b : Set (Bin K s)) = Metric.closedBall 0 1 := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right]
    rfl
  have hb : Thick b := ⟨eq.symm ▸ Metric.closedBall_mem_nhds _ zero_lt_one,
    eq.symm ▸ isCompact_closedBall _ _⟩
  refine ⟨Bin.polar b, b, ?_, hb, fun _ => Iff.rfl⟩
  have hn : (Bin.polar b : Set (Bin K s)) ∈ 𝓝 0 :=
    mem_of_superset hb.nhd fun x hx y hy => Bin.ψ_small ((norm_mul_le _ _).trans
      (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy))
  obtain ⟨C,hC⟩ := Bin.bound hb.nhd
  refine ⟨hn, (isCompact_closedBall 0 C).of_isClosed_subset
    ((Bin.polar b).isClosed_of_isOpen ((Bin.polar b).isOpen_of_mem_nhds hn)) fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hC x hx

end Pad

end OAI.NumberTheory.RankCircuits.LT
