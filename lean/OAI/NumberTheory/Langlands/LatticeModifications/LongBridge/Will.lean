module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Prism.Pledge
public import OAI.NumberTheory.Langlands.BTBasic

/-! Pledged maps send every slit in the region. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter Pane
open scoped Topology

private lemma reach_slit {Λ : Type*} [Lattice Λ] [Ranked Λ] [RankCC Λ] [BT Λ]
    {M : Λ} {L : ℝ → ℝ → Λ} (p : Reach M L)
    {j x : ℝ} (hj : 0 < j) {Y : Λ}
    (h : ∀ i ∈ Set.Ioo 0 j, ∀ t, 0 ≤ t → Y ≤ L i t ⊔ shift M (-x)) :
    Y ≤ slit M L j x := by
  refine Reach.le_slit.mpr fun t ht => ?_
  let Z := L j t ⊔ shift M (-x)
  have step (i) (hi : i ∈ Set.Ioo 0 j) : Y ≤ shift Z ((j-i)*t) := by
    unfold Z
    rw [shift_sup]
    refine (h i hi t ht).trans (sup_le_sup ?_ ?_)
    · rw [← p.clip hi.1.le hi.2.le ht]
      exact inf_le_right
    · exact le_shift _ (mul_nonneg (sub_nonneg.mpr hi.2.le) ht)
  have ht' : Tendsto (fun i => (j-i)*t) (𝓝[<] j) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := j)).sub
      (show Tendsto (fun i => i) (𝓝[<] j) (𝓝 j) from tendsto_id'.mpr nhdsWithin_le_nhds)).mul_const t
  have e : gap Y (shift Z 0) = 0 := by
    refine tendsto_nhds_unique (((continuous_gap_shift Y Z).tendsto 0).comp ht')
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hj] with i hi
    exact (gap_eq_zero.mpr (step i hi)).symm
  simpa using gap_eq_zero.mp e

variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

namespace Prism

/-- Slit as a cut in ambient flat. -/
abbrev slitCut (p : Prism A d) (a : A) (j x : ℝ) :=
  d.get (p.film.ker j x a)

variable [g.U.CI]
variable {p q : Prism A d} {c : Clock} {s : Scope μ Ω} {j : ℚ} {f : Mor p.X q.X}

lemma Fenced.slit_main (hp : p.Fenced μ j) (pos : 0 < j)
    (a) {x} (hx : 0 ≤ x) :
    p.slitCut a j x ≤ p.m :=
  d.get_mono (((hp.lens.reach a).isSlit (by exact_mod_cast pos.le)).le hx)

lemma Fenced.slit_leaf (hp : p.Fenced μ j) (a)
    {x} (hx : 0 ≤ x) {n} (ht : 0 ≤ c.t n)
    (hi : c.ask j n 0 ∈ Set.Ioo 0 (j : ℝ)) :
    p.slitCut a j x ≤ p.leaf c j a n 0 ⊔ (d.τ x _).push p.m := by
  have r := hp.lens.reach a
  have hb : p.edge c j a n 0 ≤ BL.base _ := (r.le hi.1.le ht).trans hp.le
  rw [m, ← hp.flat.get_move_neg hx hp.le, leaf, ← hp.flat.get_sup hb]
  exact d.get_mono ((Reach.slit_le _ _ _ _ ht).trans
    (sup_le_sup_right (r.anti hi.1.le hi.2.le ht) _))

lemma Pledge.will (hp : p.Fenced μ j) (hq : q.Fenced μ j)
    (hc : c.Valid) (pos : 0 < j) (h : Pledge p q c s j f)
    {a} (le : a ≤ Ω) {x} (hx : 0 ≤ x) :
    f.push (p.slitCut a j x) ≤ q.slitCut a j x := by
  let Q := (d.τ x _).push q.m
  let Y := f.push (p.slitCut a j x) ⊔ Q
  have thick : d.Thick Y :=
    ((hq.flat.get_thick q.M).tick hx).mono le_sup_right
  refine le_trans le_sup_left ((hq.flat.lat_le_iff thick).mp
    (reach_slit (hq.lens.reach a) (by exact_mod_cast pos) ?_))
  intro i hi t ht
  have r := hq.lens.reach a
  change _ ≤ _ ⊔ q.M.move (-x)
  rw [hq.flat.lat_le_iff thick, hq.flat.get_sup ((r.le hi.1.le ht).trans hq.le),
    hq.flat.get_move_neg hx hq.le]
  let S := d.get (q.L a i t) ⊔ Q
  change Y ≤ S
  refine error_zero.mp (le_antisymm (ge_of_tendsto (h.payment hp hq hc pos le) ?_) bot_le)
  filter_upwards [
    s.season.eventually (hc.late.eventually (eventually_ge_atTop t)),
    s.season.eventually ((hc.approach pos 0).eventually (lt_mem_nhds hi.2)),
    s.season.eventually (hc.inside pos 0)] with u tu iu bound
  have hu := ht.trans tu
  apply error_mod
  · have shiftCut : f.push ((d.τ x _).push p.m) ≤ Q := by
      rw [← Mor.seq_push, d.natural, Mor.seq_push]
      exact Mor.push_mono _ h.base
    refine sup_le ?_ (le_trans (show Q ≤ S from le_sup_right) le_sup_right)
    refine (f.push_mono (hp.slit_leaf a hx hu bound)).trans ?_
    rw [Mor.push_sup]
    exact sup_le_sup le_rfl (shiftCut.trans le_sup_right)
  · exact (d.get_mono ((r.anti hi.1.le (le_of_lt iu) hu).trans (r.nest hi.1.le ht tu))).trans
      le_sup_left

end Prism
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
