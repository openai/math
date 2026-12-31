module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Passage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# An aperture slot is a safe passage of testers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Supply PIT Wall Lab _root_.CategoryTheory

variable {r : Wall.Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids} {i : v.Ramp x} {h : v.Linked i o}

namespace Arena.Ramp
open Facade

/-- The route from unary to peak for a slot. -/
def passage (i : v.Ramp x) (y : Pod S B) (sat a b : ℚ) : Route x.P.ι v.m.Q.ι :=
  (Route.shift (-offset v y sat a b)).comp i.map.route

variable {sat a b : ℚ}

lemma pull : (i.passage y sat a b).pull =
    Euler.pull (offset v y sat a b) i.map.route.lin := by
  unfold Route.pull
  have e : -(i.passage y sat a b) 0 = offset v y sat a b := by
    simp [passage,Counter.Map.route]
  rw [e]
  rfl

lemma safe (g : v.m.IsRamp i.map) :
    (i.passage y sat a b).Safe x.P.cone v.m.Q.cone := by
  have h : -offset v y sat a b ∈ v.m.Q.cone.ctube := by
    change v.m.Q.cone.NN (im (-(rc _)))
    rw [map_neg,im_rc,neg_zero]
    exact v.m.Q.cone.nn_zero
  exact (Route.enters_shift h).toSafe.comp (g.good.safe g.mount.healthy g.source)

lemma hor (g : v.m.IsRamp i.map) (z : ℂ) :
    i.passage y sat a b (x.P.dir.old (z • rc (qr x.H))) =
      z • hor v x - offset v y sat a b := by
  rw [passage,Route.comp_apply,Route.shift_apply,sub_eq_add_neg,
    Counter.Map.route,Route.ofReal_apply]
  change cx _ (x.P.dir.old.lin (z • rc (qr x.H))) + _ = _
  rw [map_smul,map_smul,Route.real,Counter.dir_old_vec,cx_rc,
    i.map.vec_hor,g.wd]
  rfl

end Arena.Ramp

lemma Asked.passage {sat a b w F} (s : Asked h (v.target y sat) a b w F)
    (g : v.m.IsRamp i.map) :
    Test.Passage (S := x.test) (U := v.test o) F (i.passage y sat a b) where
  safe := Arena.Ramp.safe g
  packet {p} hp := by
    obtain ⟨ok,j,_⟩ := s.over
    refine ⟨_,?_,?_,⟨j p⟩⟩
    · calc
        (v.test o).rank (h.prepend ok p)
            = (v.edict o).program.test.rank w * (v.edict o).program.test.rank (h.packet p) :=
              w.ok.toParcel.rank_mul (h.packet p).ok.toParcel
        _ = 1 := by rw [s.rank,one_mul,h.rank_packet]; exact hp
    · have e : (v.test o).label (h.prepend ok p) =
          v.target y sat a b + i.map.mat (x.test.label p) := by
        rw [← s.label]
        change _ = _ + i.map.mat (x.P.ledger.label p.val.tag.width p.val.tag.yaw)
        rw [g.forward v.U p.ok.approaches.supports]
        exact v.m.label_add ..
      rw [e,Arena.Ramp.passage,Route.comp_apply,Route.shift_apply,
        Counter.Map.route,Route.ofReal_apply,map_neg,cx_rc,
        g.good.qr_mat g.mount.healthy,map_add,map_add]
      unfold Facade.offset
      abel

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
