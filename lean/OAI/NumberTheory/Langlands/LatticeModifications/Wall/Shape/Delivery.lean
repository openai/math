module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Sailing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lease
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull

/-!
# Actions on marked chambers
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)
  {Y Y' : Space R.k} {f : Y ⟶ S.poles} {f' : Y' ⟶ S.poles}
  {t m t' m' : ℕ∞} {A : R.Alg}

instance : RoadAPI S := ⟨cross_bridge⟩

abbrev convoy (s : S.Safe t m f) : (S.street m).Action
    (pb.snd (S.shore t m f) (S.seat m)) := (S.portSail s).pull (S.seatMap m)

variable {l l' : ℕ∞}

abbrev deliver (h : S.Fits m l) (s : S.Safe t m f) : (S.gd l).Action
    (pb.snd (S.shore t m f) (S.run h)) := (S.portSail s).pull (S.runMap h)

variable {S}
variable (h : S.Fits m l) (h' : S.Fits m' l')
  (s : S.Safe t m f) (s' : S.Safe t' m' f')

lemma deliver_board :
    (S.deliver h s).Equivariant (S.convoy s) (S.bridgeMap h) (S.board t h f) where
  over _ := rfl
  act _ _ _ := Subtype.ext (Prod.ext rfl ((S.bridgeMap h).tgt _).symm)

lemma pass_convoy (a : (S.street m).arr A) (d) (e) :
    (S.pass t m f).app ((S.convoy s).act a d e) = (S.pass t m f).app d := rfl

lemma target_deliver (a : (S.gd l).arr A) (d) (e) :
    (S.target t h f).app ((S.deliver h s).act a d e) = (S.target t h f).app d := rfl

variable (ht : t ≤ t') (hm : m ≤ m') (hl : l ≤ l') (g : Y' ⟶ Y) (eq : g ≫ f = f')

lemma convoy_shipMap :
    (S.convoy s').Equivariant (S.convoy s) (S.lowerTrimMap hm)
      (S.shipMap ht hm g eq) where
  over _ := rfl
  act a d e := Subtype.ext (Prod.ext
    ((portSail_portMap ht hm g eq s s').act ((S.seatMap m').arr.app a) d.val.1
      (by rw [GD.Map.src,e]; exact d.property.symm))
    ((S.lowerTrimMap hm).tgt _).symm)

lemma deliver_leaseMap :
    (S.deliver h' s').Equivariant (S.deliver h s) (S.forgetMap hl)
      (S.leaseMap h h' ht hm hl g eq) where
  over _ := rfl
  act a d e := Subtype.ext (Prod.ext
    (((portSail_portMap ht hm g eq s s').act ((S.runMap h').arr.app a) d.val.1
      (by rw [GD.Map.src,e]; exact d.property.symm)).trans
        ((S.portSail s).act_congr (congrArg (·.app a) (S.cross_run_arr h h' hm hl)) rfl))
    ((S.forgetMap hl).tgt _).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
