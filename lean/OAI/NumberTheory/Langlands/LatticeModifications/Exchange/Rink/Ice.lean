module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Contest
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridSplit
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen.ConeCost
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Y grid and charge calculations in Exchange
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

open Pair Finset
open scoped Ac

universe u v

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type}
  {x : Hall.{u} S} {y : Hall.{v} S}
  {g : Game x y M ι} {Ω : M} {r : TicketRun x y ι}

variable {b : Booth y} {t : ℝ}

abbrev ice (b : Booth y) := b.screen.grid
abbrev shot (b : Booth y) := (ice b).eval b.shape.box
abbrev mass (b : Booth y) (X : y.cat.ac) := len y.coeff (shot b X)
abbrev mark (g : Game x y M ι) (X : y.cat.ac) := g.ψ (y.cat.unpack X)

variable {X Y : y.cat.ac}

theorem ice_good (tic : Ticket g b t) : (ice b).Good :=
  tic.good.projects.good

private theorem zero_mark (tic : Ticket g b t) (hx : (ice b).Pos X)
    (hz : mass b X = 0) : mark g X = 0 := by
  apply abs_nonpos_iff.mp
  refine (tic.bound _).trans (mul_nonpos_of_nonneg_of_nonpos tic.nonneg ?_)
  refine (tic.good.projects.cost_pos hx).trans ?_
  change _ * mass b X ≤ 0
  rw [hz, mul_zero]

variable [GeneralizedBooleanAlgebra M] [Finite ι]

theorem mark_bound (h : Good g) (tic : Ticket g b t)
    (hx : (ice b).Pos X) (hy : (ice b).Pos Y)
    (f : Mor X Y) {e : ℝ} (he : rk ((shot b).map f).ker ≤ e) :
    |mark g Y - mark g X| ≤ t * (mass b Y - mass b X + 2 * e) := by
  obtain ⟨Z,a,tri⟩ := y.cat.cone f.untri
  have cost := tic.good.projects.cost_cone tri hx hy
  change b.price.mass Z ≤ 1/250 * (mass b X + mass b Y -
    2 * rk ((shot b).map f).range) at cost
  have eq : rk ((shot b).map f).ker + rk ((shot b).map f).range = mass b X :=
    (len _).ker_add_rk _
  have nn := b.price.mass_nonneg Z
  unfold mark
  rw [h.charge tri.ext, add_sub_cancel_left]
  refine (tic.bound Z).trans (mul_le_mul_of_nonneg_left ?_ tic.nonneg)
  linarith only [he,eq,nn,cost]

theorem mark_mono (h : Good g) (tic : Ticket g b t)
    {f : Mor X Y} (m : (ice b).Mono f) :
    |mark g Y - mark g X| ≤ t * (mass b Y - mass b X) := by
  have he : rk ((shot b).map f).ker ≤ 0 := by
    rw [(m.monic _).ker, Sb.rk_bot]
  simpa using mark_bound h tic m.source m.target f he

theorem mark_cycle (h : Good g) (tic : Ticket g b t)
    {A : ℕ → y.cat.ac} {d : ∀ i, Mor (A i) (A (i+1))}
    (ha : ∀ i, (ice b).Pos (A i)) (hd : (ice b).Pointwise d)
    {n : ℕ} (hz : mass b (A (n+1)) = 0) :
    ∑ k ∈ range n, (-1)^k * mark g (A (k+1)) = mark g (A 0) := by
  have hg := ice_good tic
  obtain ⟨Z,f,p,h0,hZ,tri,-⟩ := hg.split ha hd
  have recu k : mark g (A k) = mark g (Z k) + mark g (Z (k+1)) :=
    h.charge (tri k).ext
  have zero : mark g (Z 0) = 0 :=
    zero_mark tic (hZ _) ((len _).isZero ((shot b).map_isZero h0))
  have last : mark g (Z (n+1)) = 0 := by
    have m : ((shot b).map (f (n+1))).Monic :=
      (hg.short (tri _) (hZ _) (hZ _) _).monic
    apply zero_mark tic (hZ _)
    apply le_antisymm _ ((len _).nonneg _)
    rw [← hz]
    exact (len _).monic_le m
  have aux (i : ℕ) : ∑ k ∈ range i, (-1)^k * mark g (A (k+1)) =
      mark g (A 0) - (-1)^i * mark g (Z (i+1)) := by
    induction i with
    | zero => simp [recu, zero]
    | succ i ih =>
      rw [sum_range_succ, ih, recu (i+1), pow_succ]
      ring
  rw [aux, last, mul_zero, sub_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink
