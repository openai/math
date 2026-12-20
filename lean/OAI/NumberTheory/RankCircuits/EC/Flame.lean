module
public import OAI.NumberTheory.RankCircuits.EC.Quote
public import OAI.NumberTheory.RankCircuits.Freeze.Candle

/-!
# Postage for the gate

Real component is the squared norm of the label. All worlds at
once; grid input can vary arbitrarily. No inverse bound here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E) {z u : Z}

lemma candle_quote (hz : pr z ∈ J.main) (hu : pr u ∈ grid J.mainN) :
    J.Quote 3 (E.height (pr z)) (J.incl (J.candle z u)) := by
  rw [J.incl_candle (J.main_full hz) (J.main_full (main_of_grid hu))]
  have h : J.Buoy (pr (-J.b.up)) := by rw [map_neg,pr_up]; exact J.b_buoy.neg
  have t : IsOfFinAddOrder (pr (-J.b.up)) := by rw [map_neg,pr_up]; exact J.b_tors.neg
  have g : J.Buoy (pr (z-J.b.up)) := by
    rw [sub_eq_add_neg,map_add]
    exact h.add_left hz
  have ht : E.height (pr (z-J.b.up)) = E.height (pr z) := by
    rw [sub_eq_add_neg,map_add,E.height_add_tors _ t]
  rw [←ht]
  exact (g.quote_at hu).div (h.inv_at t hu)

lemma candle_stamp (hz : pr z ∈ J.main) (hu : pr u ∈ grid J.mainN) :
    J.Stamp (E.height (pr z)) (J.candle z u) :=
  (J.candle_quote hz hu).stamp

lemma lamp_quote (hz : pr z ∈ J.main) {P} (hp : P ∈ grid J.mainN) :
    J.Quote 3 (E.height (pr z)) (J.incl (J.lamp z P)) :=
  J.candle_quote hz (by rwa [pr_up])

lemma lamp_stamp (hz : pr z ∈ J.main) {P} (hp : P ∈ grid J.mainN) :
    J.Stamp (E.height (pr z)) (J.lamp z P) :=
  (J.lamp_quote hz hp).stamp

lemma gate_stamp (c) {y} (hy : pr y ∈ J.main) (x) :
    J.Stamp (E.height (pr ((J.d/c) • y))) (J.gate c y x) :=
  J.lamp_stamp (by rw [map_nsmul]; exact J.main.nsmul_mem hy _)
    ((grid _).nsmul_mem (grid_mono J.d_dvd x.prop) _)

end OAI.NumberTheory.RankCircuits.EC.Job
