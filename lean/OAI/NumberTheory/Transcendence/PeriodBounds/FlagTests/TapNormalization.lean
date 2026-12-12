module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Coupling
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.SingleMask

/-!
# Normalized taps and coupons (cold)

Adapts OAI.NumberTheory.Transcendence.PeriodRelations.Score.Paint.Solo for tap families and the new coupling
certificates. See also source for credits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Taps
open OAI.NumberTheory.Transcendence.Schanuel Presentation GHZ PhaseCost Tensor Tensor.Flat Filter Topology
open scoped Classical

variable {a b : ℝ} (p : Taps a b) (X : Type) [Fintype X] [Nonempty X]
variable {z : Profile} {d : Finset ℝ}

lemma width_palette : width (p.palette.image wall) = b-a :=
  span _ p.a_mem_palette p.b_mem_palette (fun _ => p.bounds)

lemma bank_copy (u : Plane) (i j : X) :
    (p.portLayout X).bank.rel u (fun _ => i) (fun _ => j) ↔ u ∈ p.palette.image wall → i = j := by
  simp [PortLayout.bank, portLayout, Layout.shared, mem_palette, eq_comm (a := u)]

lemma read_tile (x : X) (f) :
    PhaseCost.read ((p.tile X).gen.mat x) f = f (fun _ => x) := by
  exact congrFun (probe_mulVec ..) _

lemma vec_tile : ThermalPrice.vec (p.tile X).gen.mat = draw (fun x => (x,fun _ => x)) 1 := by
  refine read_ext fun f => ?_
  simp_rw [read_vec, read_tile, read_emit]

lemma income_tile (hz : z.Tight) (s : Side) :
    income z s (p.tile X) = 0 := by
  have pay : width (p.palette.image wall) / 2 * PhaseCost.size X + (p.tile X).pay = 0 := by
    rw [p.width_palette]
    exact add_neg_cancel _
  refine tendsto_nhds_unique (tendsto_net hz ..) ?_
  rw [← pay]
  refine (((s.tends_hub_width p.palette_nonempty).mul_const _).add_const _).congr fun h => ?_
  rw [net, vec_tile, sub_mul, charge_copy hz _ (Finset.insert_nonempty ..)]
  intro u i j
  change ((Layout.atom _ _).prod (p.portLayout X).bank).rel _ _ _ ↔ _
  simp [p.bank_copy, or_imp]

lemma spot_tile (hz : z.Tight) (hp : p.palette ⊆ d) :
    Spot z d (p.tile X) :=
  ⟨p.field X _, (p.sites_modem X).trans (Finset.insert_subset_insert _ hp),
    p.income_tile X hz⟩

@[implicit_reducible] def coupon : Tile Unit where
  gen := {
    portLayout := p.portLayout X
    mat := Matrix.of fun _ => draw (fun x _ => x) 1
    surj := surj_unit (draw_one_ne _)
  }
  pay := -((b-a) * PhaseCost.size X)

lemma read_coupon (f) :
    PhaseCost.read ((p.coupon X).gen.mat ()) f = ∑ x, f (fun _ => x) :=
  read_emit _ _

lemma spot_coupon (hz : z.Tight) (hp : p.palette ⊆ d) : Spot z d (p.coupon X) := by
  have vec : ThermalPrice.vec (p.coupon X).gen.mat = draw (fun x => ((), fun _ => x)) 1 := by
    refine read_ext fun f => ?_
    rw [read_vec, Fintype.sum_unique]
    exact (read_coupon ..).trans (read_emit ..).symm
  refine ⟨?_, (p.sites_modem X).trans (Finset.insert_subset_insert _ hp), fun s => ?_⟩
  · intro x y
    dsimp [coupon, draw]
    refine sum_mem fun _ _ => ?_
    split
    · exact one_mem _
    · exact zero_mem _
  · refine tendsto_nhds_unique (tendsto_net hz ..) (tendsto_const_nhds.congr fun h => ?_)
    rw [net, vec, charge_copy hz _ (p.palette_nonempty.image wall),
      width_palette, size_unit, mul_zero, sub_zero]
    · exact (add_neg_cancel _).symm
    · intro u i j
      change ((Layout.atom _ _).prod (p.portLayout X).bank).rel _ _ _ ↔ _
      simp [bank_copy]

lemma prints_curtain : Prints (p.tile X) (Tile.curtain X a b) := by
  obtain ⟨i,hi⟩ := p.has_a
  obtain ⟨j,hj⟩ := p.has_b
  refine Prints.of (fun w => (w i, w j)) rfl ?_ ?_
  · intro t _ _ h
    exact ⟨fun e => h i (e.trans hi.symm), fun e => h j (e.trans hj.symm)⟩
  · intro x f
    rw [read_tile, read_curtain]

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Taps
