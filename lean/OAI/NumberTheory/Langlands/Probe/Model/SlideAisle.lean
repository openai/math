module

public import OAI.NumberTheory.Langlands.Probe.Model
public import OAI.NumberTheory.Langlands.Price.RelationAPI
import OAI.NumberTheory.Langlands.Probe.RelayBounds
import OAI.NumberTheory.Langlands.Price.PolyHolo
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Phase monotonicity under real slides

Like `Comparison`'s shifted-trace argument, here with different base
parameters in two traces, shifted by an arbitrary nonnegative real
vector. After an additional strict shift the edge estimates overlap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open DG CategoryTheory Filter Topology

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
  {C : DGCat.{0}} [Stable C] {A : TriCat.{0}}
  {Γ : (ι → ℚ) → C.triCat ⥤ A} {P : Price A}
  {V : (ι → ℂ) → Price C.triCat} (m : Model d Γ P V)
  {z w : ι → ℂ} (hz : z ∈ upper)
  (im : ∀ i, (z i).im = (w i).im)
  (le : ∀ i, (z i).re ≤ (w i).re)
  [Price.RelationAPI]

include m hz im le

/-- Low phases remain low when real parts increase. -/
lemma Model.low_to_right {p X} (h : (V z).Low p X) : (V w).Low p X := by
  have hw : w ∈ upper := fun i => im i ▸ hz i
  have r : Relay Γ Γ P P C.eta.h 0 0 :=
    ⟨fun h => by rw [sub_zero]; exact h,
     fun h => by rw [add_zero]; exact h,
     fun _ => ⟨1, one_pos, fun _ => by rw [one_mul]; exact le_rfl⟩⟩
  obtain ⟨L,glob⟩ := r.global_bound m.toView m
  refine (V w).low_of_forall fun q hq => ?_
  have ev := (Price.tendsto_iff.mp (m.trace_tendsto hw)) (q - p) (sub_pos.mpr hq)
  obtain ⟨t,c,ht⟩ :=
    ((ev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have moved : (V (traceAt z 0 Complex.I)).SendsLow
      (V (traceAt w t Complex.I)) C.eta.h 0 := by
    have i_mem : Complex.I ∈ Price.uhp := by show 0 < Complex.I.im; simp
    refine (Price.RelationAPI.low
      (fun x => V (traceAt z 0 x)) (fun x => V (traceAt w t x)) C.eta).halfPlane
      (m.poly_trace hz 0).holoOn (m.poly_trace hw t).holoOn
      ⟨_, i_mem, m.complete _, m.complete _,
        r.mapBounded m.toView m (traceAt_upper hz _ i_mem) (traceAt_upper hw _ i_mem)⟩
      ⟨L, fun _ a => (glob _ (traceAt_upper hz _ a) _ (traceAt_upper hw _ a)).low⟩
      ⟨∅, Set.countable_empty, fun u _ l hl => ?_⟩ _ i_mem
    obtain ⟨y,lo,hi⟩ := between_spot hz
      (show u + 0 < u + t from add_lt_add_right ht u)
    have lo' (i) : spot w (u+t) i < real y i := by
      refine lt_of_le_of_lt ?_ (lo i)
      unfold spot
      rw [im]
      linarith only [le i]
    have loss := ((trace_left d hz hi).add (trace_right d lo')).add_const 0
    rw [zero_add, zero_add] at loss
    filter_upwards [loss.eventually (gt_mem_nhds hl), self_mem_nhdsWithin] with x lx hx
    intro p' Y
    exact r.low_of m.toView m (traceAt_upper hz _ hx) (traceAt_upper hw _ hx) y lx
  rw [traceAt_zero] at moved
  exact (V w).low_mono (c.disp.symm.low (moved h)) (by linarith)

/-- High phases remain high when real parts decrease. -/
lemma Model.high_to_left {p X} (h : (V w).High p X) : (V z).High p X :=
  (V z).high_of_orth fun _ l => (V w).orth h (m.low_to_right hz im le l)

end OAI.NumberTheory.Langlands.Probe
