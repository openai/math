module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.SceneIndex
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Assembling the graded shaft
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith Mixed
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

private theorem neutral_epic {S : Arith} {X Y : S.Bundle}
    (hx : X.Neutral) (hy : Y.Neutral) {f}
    (h : (X.map Y f).push ⊤ = ⊤) :
    f.Epic := by
  have hr : Y.IsSat ⊤ f.range :=
    ⟨by rw [X.fiber_range Y, ← Mor.push_top, h], (hx.obj.coker hy.obj f).isBundle⟩
  rw [Mor.epic_iff_range]
  exact top_unique (hr.le_iff.mpr le_top)

namespace Scene.Path

variable [∀ i, (A i).R.Coherent] [∀ i p, ((A i).prime p).canSpec.Good]
  {s : Scene r n} (h : s.Path)
  {w v : ℝ} {a : Ix}

include h

theorem final_node (hw : 0 ≤ w) : (s.final.node w).Valid 1 w where
  mult_nonneg := zero_le_one
  width_nonneg := hw
  neutral := (s.rack w).neutral (h.ready hw)
  rank := by rw [one_mul]; exact (s.rack w).width (h.ready hw)
  rank_L ha := (h.rank_L hw ha).trans (one_mul _).symm
  sup := h.final_sup hw
  clear ha := by
    refine le_antisymm (((s.rack w).neutral (h.ready hw)).nonpos _) ?_
    have e := (h.read_L hw ha).fee (h.ready hw) (h.ceiling_L hw ha)
    rw [EReal.coe_zero, EReal.neg_le, neg_zero] at e
    exact e

omit [∀ i p, ((A i).prime p).canSpec.Good] in
private theorem top_push (g : Hop w v a) :
    ((s.final.X w).map (s.final.X v) (s.final.rad w v a)).push ⊤ = ⊤ := by

  refine Rack.Read.strict (h.admits g) ((s.rack w).read_top (h.ready g.src))
    ((s.rack v).read_top (h.ready g.tgt)) (h.level g.src) (h.level g.tgt) ?_ ?_
  · apply (h.level_L g.src g.nn).congr
    filter_upwards [h.valid] with i hi
    rw [top_inf_eq]
    exact (hi.link g).ker.symm
  · filter_upwards [h.valid] with i hi
    unfold Panel.direct
    rw [Mor.push_top]
    exact (((s.rail w).X i).epic_map _ (hi.link g).epic).range

private theorem index_push (g : Hop w v a) {j} (hj : 0 ≤ j) :
    ((s.final.X w).map (s.final.X v) (s.final.rad w v a)).push ((s.final.node w).L (a+j)) =
      (s.final.node v).L j := by
  have haj := add_nonneg g.nn hj
  refine Rack.Read.strict (h.admits g) (h.read_L g.src haj) (h.read_L g.tgt hj)
    (h.level_L g.src haj) (h.level_L g.tgt hj) ?_ (h.valid.mono fun _ hi => (hi.link g).push hj)
  apply (h.level_L g.src g.nn).congr
  filter_upwards [h.valid] with i hi
  change ((s.s i).node w).L a = ((s.s i).node w).L (a+j) ⊓
    (((s.s i).X w).map _ ((s.s i).rad w v a)).ker
  rw [(hi.link g).ker]
  exact (inf_eq_right.mpr (index_le (hi.node g.src) g.nn (le_add_of_nonneg_right hj))).symm

theorem final_link (g : Hop w v a) :
    (s.final.node w).Link (s.final.node v) a (s.final.rad w v a) := by
  refine ⟨neutral_epic (h.final_node g.src).neutral (h.final_node g.tgt).neutral (h.top_push g),
    ?_, h.index_push g⟩
  let f := (s.final.X w).map (s.final.X v) (s.final.rad w v a)
  have hf : f.push ⊤ = ⊤ := h.top_push g
  have hp : f.push ((s.final.node w).L a) = ⊥ := by
    have hv : (s.final.node v).L 0 = ⊥ := by
      symm; refine eq_of_le_of_rk_ge bot_le ?_
      rw [h.rank_L g.tgt le_rfl, map_zero, min_eq_right g.tgt]
      exact ((len B.R.G).sb_bot _).ge
    simpa only [add_zero, hv] using h.index_push g (j := 0) le_rfl
  symm
  change _ = f.ker
  refine eq_of_le_of_rk_ge ?_ ?_
  · rw [← Mor.pull_bot, ← Mor.push_le_iff, hp]
  · have e : rk (f.push ⊤) + rk (⊤ ⊓ f.ker) = rk (⊤ : (s.final.X w).Cut) :=
      (len B.R.G).sb_push_add f ⊤
    rw [hf, top_inf_eq, Sb.rk_top, Sb.rk_top] at e
    change (s.rack v).Z.rank + rk f.ker = (s.rack w).Z.rank at e
    rw [Rack.width _ (h.ready g.tgt), Rack.width _ (h.ready g.src)] at e
    rw [h.rank_L g.src g.nn, min_eq_right g.degree_le]
    linarith only [e, g.sub_degree]

/-- The graded shaft. -/
theorem final_shaft : s.final.toShaft.Valid 1 where
  node := h.final_node
  link := h.final_link
  id {w} hw := by
    have e : (s.rack w).lift (s.rack w) (s.rad w w 0) =
        (s.rack w).lift (s.rack w) (fun _ => aid _) :=
      (s.rack w).lift_congr _ (h.admits (Hop.zero hw)) (h.valid.mono fun _ hi => hi.id hw)
    exact e.trans ((s.rack w).lift_id (h.ready hw).active)
  comp {w v u a b} g t :=
    ((s.rack w).lift_seq (s.rack v) (s.rack u) (h.admits g) (h.admits t)).symm.trans
      ((s.rack w).lift_congr _ ((h.admits g).seq (h.admits t))
        (h.valid.mono fun _ hi => hi.comp g t))

end Scene.Path

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
