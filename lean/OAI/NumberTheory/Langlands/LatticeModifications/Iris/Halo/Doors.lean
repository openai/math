module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Strip.Allow

/-!
# Doors

Wing denominator for each sector. Behind door i, paying even a bid
forces buying more, tested via a satellite sensor. Doors simultaneously
serve all cells of the partition, enabling independent cost splitting.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}

theorem claim {X : Cord d} [Rich X] {a c f : Patch X} {b}
    (h : a ⊓ c ≤ f) (k : lag b a ≤ f) : toll a f ≤ coin b a c := by
  rw [coin_face,←via_inf a (lag b a ⊔ c), inf_comm]
  apply upper_toll
  apply (IsModularLattice.sup_inf_le_assoc_of_le _ (swallow b a)).trans
  rw [inf_comm]
  exact sup_le k h

set_option linter.unusedSectionVars false

variable {Z M : Type} [GeneralizedBooleanAlgebra M] {g : Country Z M} {l : LiftSeed Z M d}
variable [Rich l.V] [Rich l.Y] [Rich l.Ym]

def Play.stage (e : Play g l) (F : Cord d) [Rich F] (f) := wall F (buy e.t f)

namespace Strip
variable {e : Play g l} (r : Strip e)

def base (i) := r.R.h + r.R.bid i
def surcharge (i) := r.R.fee + r.R.screen i r.w
def core (i) := buy l.sat (core_fee r.R r.u i)

theorem surcharge_fair (i) : Fair (r.surcharge i) :=
  fair_add r.fee (fair_badge r.wp.le _)

theorem base_fair (i) : Fair (r.base i) := fair_add r.h (r.bid i)

theorem target_fair (i) : Fair (r.target i) :=
  fair_add (fair_add r.h (fair_bump r.shine i)) (r.bid i)

theorem core_fair (i) : Fair (core_fee r.R r.u i) := fair_badge r.wp.le _

theorem core_lag (i) : lag r.w ⊤ ≤ r.core i := by
  rw [←bought e.valid.y.toGood,←dearer e.valid.y.toGood fair_zero r.wp.le]
  apply dear e.valid.y.toGood (r.core_fair i) (fair_plus fair_zero r.wp.le)
  intro z
  simp only [core_fee,badge,plus,Pi.zero_apply,zero_add]
  split
  · exact le_rfl
  · exact r.wp.le

variable (F : Cord d) [Rich F]

def door (i) := lift r.w (box (e.stage F (r.surcharge i)) (r.core i))

theorem inside (i) : r.flag F r.Ω ≤ r.door F i := by
  have fk := fair_flag g r.fee r.Ω r.up.le r.shine.t_pos.le
  rw [door,←lag_gc,flag,←curtain_lag,Play.stage,core,←curtain_box,
    ←dearer e.ready.pair.toGood fk r.wp.le,
    ←bought_toll e.ready.pair.rectangle (r.surcharge_fair i) (r.core_fair i)]
  exact curtain_le _ (e.ready.pair.dominates (fair_plus fk r.wp.le)
    (fair_toll (r.surcharge_fair i) (r.core_fair i)) (r.shine.inward i _ r.fee))

theorem free_pass {i j} (hne : i ≠ j) :
    wall l.Y (e.stage F (r.base i)) ≤ r.door F j := by
  rw [door, ←lag_gc, wall,←box_lag]
  refine box_le (wall_le F (dear e.ready.thick (r.surcharge_fair j)
    (r.base_fair i) ?_)) (r.core_lag j)
  intro z
  simp only [surcharge,base,Country.Ray.fee,Pi.add_apply,add_assoc,Country.Ray.screen,badge]
  apply add_le_add le_rfl
  split
  · exact r.shine.slack j i hne.symm _ ‹_›
  · rw [add_zero]; exact r.shine.high i _

theorem base_surcharge (i) :
    lag r.w (e.stage F (r.base i)) ≤ e.stage F (r.surcharge i) := by
  rw [Play.stage, ←wall_lag, ←dearer e.ready.thick (r.base_fair i) r.wp.le]
  apply wall_le _ (dear e.ready.thick (r.surcharge_fair i)
    (fair_plus (r.base_fair i) r.wp.le) _)
  intro z
  exact add_le_add (add_le_add le_rfl (r.shine.high i z))
    (by unfold Country.Ray.screen badge; split; exact le_rfl; exact r.wp.le)

theorem base_target (i) :
    lag r.R.b (e.stage F (r.base i)) ≤ e.stage F (r.target i) := by
  rw [Play.stage, ←wall_lag, ←dearer e.ready.thick (r.base_fair i) r.shine.b_pos.le]
  apply wall_le _ (dear e.ready.thick (r.target_fair i)
    (fair_plus (r.base_fair i) r.shine.b_pos.le) _)
  intro z
  simp only [base,target,plus,Pi.add_apply]
  linarith only [(r.shine.bump i z).2]

theorem dues (i) :
    lag r.w (e.stage F (r.base i)) ⊓ lag r.R.b (e.stage F (r.surcharge i)) ≤
      lag r.w (e.stage F (r.target i)) := by
  simp only [Play.stage, ←wall_lag, ←wall_inf]
  have h := fair_plus (r.base_fair i) r.wp.le
  have k := fair_plus (r.surcharge_fair i) r.shine.b_pos.le
  rw [←dearer e.ready.thick (r.base_fair i) r.wp.le,
    ←dearer e.ready.thick (r.surcharge_fair i) r.shine.b_pos.le,
    ←dearer e.ready.thick (r.target_fair i) r.wp.le, ←expensive e.ready.thick h k]
  apply wall_le _ (dear e.ready.thick (fair_plus (r.target_fair i) r.wp.le) (fair_max h k) _)
  intro z
  simp only [plus,target,base,surcharge,Country.Ray.fee,Country.Ray.screen,Pi.add_apply,
    Pi.sup_apply,badge]
  split
  · exact le_sup_of_le_right (by
      rw [r.shine.tight i z ‹_›]
      linarith only [(r.shine.bump i z).2])
  · exact le_sup_of_le_left (by linarith only [show ¬ 0 < r.R.bump i z from ‹_›])

variable {F}

theorem inspect {i} {q : Sensor l.Y r.s} (spot : q.Spots (r.core i) r.R.b)
    {p} (hb : p ≤ wall q.D (e.stage F (r.base i)))
    (h : (q.lens _).push p ≤ wall q.E (r.door F i)) :
    p ≤ wall q.D (e.stage F (r.target i)) := by
  apply (((rich_fee e.ready.thick (r.target_fair i)).wall F).wall q.D).reflect r.wp.le
  change lag r.w p ≤ lag r.w (wall q.D (e.stage F (r.target i)))
  rw [←wall_lag]
  apply le_trans _ (wall_le q.D (r.dues F i))
  rw [wall_inf,wall_lag,wall_lag]
  apply le_inf (lag_le hb)
  apply le_trans _ (q.retina spot (rich_fee e.valid.y.toGood (r.core_fair i))
    ((rich_fee e.ready.thick (r.surcharge_fair i)).wall F))
  apply le_inf
  · apply (lag_le hb).trans
    rw [←wall_lag]
    exact wall_le _ (r.base_surcharge F i)
  · rw [←Reach.gc,Reach.comm]
    apply (lag_le h).trans
    rw [←wall_lag]
    exact wall_le _ ((lag_gc ..).mpr le_rfl)

/-- Detector cost, in any plant containing the landing. -/
theorem detector {i} {q : Sensor l.Y r.s} (spot : q.Spots (r.core i) r.R.b)
    {p} (hb : p ≤ wall q.D (e.stage F (r.base i)))
    {a} (ha : (q.lens _).push p ≤ wall q.E a) :
    r.s • toll p (wall q.D (e.stage F (r.target i))) ≤
      coin r.R.b (wing (r.door F) a i) (r.door F i) := by
  have cut : toll p (wall q.D (e.stage F (r.target i))) ≤
      coin r.R.b p ((q.lens _).pre (wall q.E (r.door F i))) := by
    apply claim
    · apply r.inspect spot (inf_le_of_left_le hb)
      rw [Reach.gc]
      exact inf_le_right
    · apply (lag_le hb).trans
      rw [←wall_lag]
      exact wall_le _ (r.base_target F i)
  apply (smul_le_smul_of_nonneg_left cut r.sp.le).trans
  conv_rhs => rw [←coin_wall (r.pure_receiver q)]
  rw [←coin_image]
  refine coin_lower _ (wall_wing _ i ha (fun j h => ?_)) _
  exact ((q.lens _).push_le hb).trans ((q.send _).trans (wall_le _ (r.free_pass F h)))

end Strip

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
