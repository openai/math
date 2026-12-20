module

public import OAI.NumberTheory.ShaFiniteness.FS.Send

/-!
# Evaluation on full reductions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.Cabinet

open OAI.NumberTheory.RankCircuits WC

variable {D : Script} (C : Cabinet D)

abbrev hotEv (s w u) : (C.V w).loc u ⟶ₜ (C.slot s).loc u :=
  (C.V w).hot ((C.slot s).can w) (C.ev s w) u

abbrev hotSend (T : D.R) (w w' u) : (C.V w).loc u ⟶ₜ (C.V w').loc u :=
  (C.V w).hot (C.V w') (C.send T w w') u

theorem integral_ev (s w) : (C.V w).Integral ((C.slot s).can w) (C.ev s w) :=
  C.ev_integral ..

theorem ev_spec (s w u) :
    (C.V w).Spec ((C.slot s).can w) (C.ev s w) u (C.hotEv s w u) :=
  (C.integral_ev s w).specialize u

variable {w w' : ℝ} {T : D.R}

theorem integral_send (ht : T.Good D.n) (hw : w + T.cost D.n ≤ w') :
    (C.V w).Integral (C.V w') (C.send T w w') :=
  C.send_integral ht hw

theorem send_spec (ht : T.Good D.n) (hw : w + T.cost D.n ≤ w') (u) :
    (C.V w).Spec (C.V w') (C.send T w w') u (C.hotSend T w w' u) :=
  (C.integral_send ht hw).specialize u


theorem hotEv_send (s) (ht : T.Good D.n) (hw : w + T.cost D.n ≤ w') (u) :
    (C.hotEv s w' u).comp (C.hotSend T w w' u) =
      ((C.slot s).hot u (D.lift T)).comp (C.hotEv s w u) := by
  apply ((C.ev_spec s w' u).comp (C.send_spec ht hw u)).sync.unique
  rw [C.ev_send s ht hw]
  exact ((C.slot s).sync (D.rat_lift ht.rat) w w' u).comp (C.ev_spec s w u).sync

theorem hotEv_send_one (s) (hw : w ≤ w') (u) :
    (C.hotEv s w' u).comp (C.hotSend 1 w w' u) = C.hotEv s w u := by
  rw [C.hotEv_send s Op.good_one (D.wc_one hw), map_one, (C.slot s).hot_one]
  rfl

end OAI.NumberTheory.ShaFiniteness.Cabinet
