module
public import OAI.NumberTheory.ShaFiniteness.FS.Width

/-!
# Unrebound slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Stage Stage.Obj Tower WC WC.Bundle Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s t : Stamp}

/-- Slot properties supplied on a realified board before calibration and rebinding.
Notably we do not yet have integral projections in separation. -/
structure Board.Olden (P : Board D W s) : Prop where
  rank_vert {T : D.R} : T.Pure → T.Rat D.n →
    len (P.vert T).range = P.obj.vol * T.rank
  integral {T : D.R} (h : T.Good D.n) (w w' : ℝ) (hc : w + T.cost D.n ≤ w') :
    (P.can w).Integral (P.can w') (P.vert T)
  enf_maps {T : D.Bop} : T.Rat → ∀ u, T.IntegralAt u.2 →
    (P.hot u T).Sends (P.enf u) (P.enf u)
  base_maps {T : D.Bop} : T.Rat → ∀ u, T.IntegralAt u.2 → T.BlockConst u.2 →
    (P.hot u T).Sends (P.base u) (P.base u)

namespace Board.Olden

variable {P : Board D W s} (h : P.Olden)
include h
omit [W.Sound]

theorem sep_spec {T : D.Bop} (k : T.Good) (w w' u) :
    (P.sep w).Spec (P.sep w') (P.act T) u (P.hot u T) :=
  ⟨P.sync k.rat w w' u, h.enf_maps k.rat u (k.integralAt _)⟩

theorem pow_other (u : FinPlace D.K) {q} (hq : q ≠ u.1) (d) :
    (P.hot u (D.lift (D.pow q d))).Sends (P.base u) (P.base u) :=
  h.base_maps (D.rat_lift (D.rat_pow ..)) u
    (fun _ => Op.integralAt_qpow_other _ _ _ _ hq) (D.blockConst_lift _ _)

theorem power (q w w' d) (hd : 0 ≤ d) (hw : w + d ≤ w') :
    (P.can w).Integral (P.can w') (P.vert (D.pow q d)) :=
  h.integral (D.good_pow q hd) w w' (by rwa [D.cost_pow q hd])

end Board.Olden

theorem Board.Olden.integral_sep {P : Board D W s} (h : P.Olden)
    {T : D.R} (k : T.Good D.n) (w w' : ℝ) (hc : w + T.cost D.n ≤ w') :
    (P.sep w).Integral (P.sep w') (P.vert T) :=
  Bundle.Fee.modify _ _ _ _ (h.integral k w w' hc)
    (fun u => ⟨_, ⟨P.sync (D.rat_lift k.rat) w w' u, h.base_maps (D.rat_lift k.rat) u
      ((D.good_lift k).integralAt _) (D.blockConst_lift _ _)⟩,
      (h.sep_spec (D.good_lift k) w w' u).sends⟩)

end OAI.NumberTheory.ShaFiniteness
