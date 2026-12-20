module

public import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Factor
public import OAI.NumberTheory.ShaFiniteness.Tape.Read
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Continuity

/-!
Sending digit cuts into pictures, on bars.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Square
open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle

variable {D : Script} {S : Square D} [TapeTheory]
variable {s : S.menu} {X Y : S.tape.Cut} {f : D.R}
variable {d w w' r : ℝ} {u : FinPlace D.K}

variable (S)

/-- Bar image by evaluation. -/
def shoot (u s w r) (X : (S.V w).obj.Cut) :=
  (S.beam u s w r).map ((S.V w).trace u r X)

omit [TapeTheory] in
theorem shoot_mono (u s w r) : Monotone (S.shoot u s w r) :=
  fun _ _ h => Obj.Hom.map_mono _ ((S.V w).trace_mono u r h)

omit [TapeTheory] in
theorem continuous_shoot (u s w r) : Continuous (S.shoot u s w r) :=
  (S.beam u s w r).continuous_map.comp ((S.V w).continuous_cut_red u ..)

theorem shoot_digit (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d)
    {X} (hx : (S.V w).Neutral X) :
    S.shoot u s d r ((S.tape.digit u.1 d w).map X) = S.shoot u s w r X := by
  rw [shoot, S.tick_image _ _ hx hr, ← Obj.Hom.comp_map, S.beam_tick hd hr hlo]
  rfl

theorem shoot_le_read (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d)
    (hx : S.tape.Small X) (w) :
    S.shoot u s w r (S.tape.sat X w) ≤ S.shoot u s d r (S.tape.read u.1 d X) := by
  rw [← S.shoot_digit hd hr hlo (S.tape.neutral_sat X w), S.tape.read_sat u.1 d hx]
  exact S.shoot_mono _ _ _ _ (le_iSup (fun v => (S.tape.digit _ d v).map (S.tape.sat X v)) w)

theorem shoot_map_read (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d)
    (hx : S.tape.Small X) (hf : f.Good D.n) :
    S.shoot u s d r ((S.tape.digAct u.1 d f).map (S.tape.read u.1 d X)) ≤
      (S.still s).trace u r (((S.slot s).vert f).map (S.pic s X)) := by
  refine le_of_tendsto ((S.continuous_shoot ..).continuousAt.tendsto.comp
    ((S.tape.digAct u.1 d f).continuous_map.continuousAt.tendsto.comp
      (S.tendsto_digit u.1 d hx))) (Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply]
  rw [← Obj.Hom.comp_map, ← S.tape.digit_act _ _ hf le_rfl, Obj.Hom.comp_map,
    S.shoot_digit hd hr hlo
      ((S.neutral w).map (S.neutral _) (S.integral_send hf le_rfl) (S.tape.neutral_sat ..))]
  refine (S.still_spec s (w + f.cost D.n) u).bar_map_le _ ?_
  rw [← Obj.Hom.comp_map, S.ev_send s hf le_rfl, Obj.Hom.comp_map]
  exact Obj.Hom.map_mono _ (S.ev_le_pic ..)

theorem shoot_read (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d)
    (hx : S.tape.Small X) :
    S.shoot u s d r (S.tape.read u.1 d X) ≤ (S.still s).trace u r (S.pic s X) := by
  simpa using S.shoot_map_read hd hr hlo hx Op.good_one

omit [TapeTheory] in
theorem shoot_sup (u s) (hr : 0 ≤ r) {X Y} (hx : (S.V w).Neutral X)
    (hy : (S.V w).Neutral Y) :
    S.shoot u s w r (X ⊔ Y) = S.shoot u s w r X ⊔ S.shoot u s w r Y := by
  have e := ((S.neutral w).trace_grade (S.neutral w) (S.V w).integral_id
    ((S.V w).spec_id u) hx hy hr).2
  rw [Obj.Hom.id_map, Bundle.bar_id, Obj.Hom.id_map] at e
  unfold shoot
  rw [e, Obj.Hom.map_sup]

omit [TapeTheory] in
theorem gap_shoot (u s w) (hr : 0 ≤ r) (X Y) :
    gap (S.shoot u s w r X) (S.shoot u s w r Y) ≤ gap X Y * r :=
  (Obj.Hom.gap_map_le_map ..).trans ((S.V w).gap_trace_le u hr X Y)

/-- Bar loss bound, by the vertical digit rebate term. -/
theorem gap_shoot_image (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d)
    (hx : S.tape.Small X) (hy : S.tape.Small Y) (hf : f.Good D.n) (w) :
    let I := (S.tape.act f).map X ⊔ Y
    gap (S.shoot u s w r (S.tape.sat I w))
        ((S.still s).trace u r (((S.slot s).vert f).map (S.pic s X) ⊔ S.pic s Y)) ≤
      gap (S.tape.read u.1 d I)
          ((S.tape.digAct u.1 d f).map (S.tape.read u.1 d X) ⊔ S.tape.read u.1 d Y) * r := by
  intro I
  have hi : S.tape.Small I := (hx.map hf).sup hy
  refine le_trans ?_ (S.gap_shoot u s d hr _ _)
  refine gap_mono (S.shoot_le_read hd hr hlo hi w) ?_
  rw [S.shoot_sup _ _ hr
    ((S.neutral d).map (S.neutral d) (S.tape.digAct_integral _ _ hf)
      (S.tape.neutral_read _ _ hx.adm))
    (S.tape.neutral_read _ _ hy.adm)]
  exact sup_le
    ((S.shoot_map_read hd hr hlo hx hf).trans ((S.still s).trace_mono _ _ le_sup_left))
    ((S.shoot_read hd hr hlo hy).trans ((S.still s).trace_mono _ _ le_sup_right))

end OAI.NumberTheory.ShaFiniteness.Square
