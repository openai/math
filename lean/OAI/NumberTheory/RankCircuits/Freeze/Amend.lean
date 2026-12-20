module

public import OAI.NumberTheory.RankCircuits.Freeze.Arrivals
public import OAI.NumberTheory.RankCircuits.Freeze.Fray
public import OAI.NumberTheory.RankCircuits.Tunnel.Witness

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}


namespace Course
variable {C D : Course z}

theorem level_congr (e : C.row = D.row) : C.level = D.level := by
  standardize with e; have h := congrArg Prod.fst e; exact h

theorem base_congr (e : C.row = D.row) : C.base = D.base := by
  rw [base,base,level_congr e]

theorem y_congr (e : C.row = D.row) : C.y = D.y := by
  rw [y,y,level_congr e]

private def cellActor (j : z.main.L) := ifst (ifst (isnd j))

private theorem sky_col (j : z.main.L) (A B : ActorMat z.E)
    (e : ∀ i, A i (cellActor (z:=z) j) = B i (cellActor (z:=z) j)) (i) :
    sky (z:=z) A i j = sky (z:=z) B i j := by
  unfold cellActor at e
  standardize with e
  classical
  simp only [Pas.bundle_apply,Pas.strand_apply,e]

theorem pilot_congr (e : C.row = D.row)
    (m : MostTiles (fun b => ∀ k, C.gamma k b = D.gamma k b)) :
    C.pilot = D.pilot := by
  have hs : z.main.Live hiSlot := by trop
  apply Obj.Iso.hom_injective
  rw [pilot,pilot,z.main.pilot_hom hs C.clearance.ready,z.main.pilot_hom hs D.clearance.ready]
  refine fray hs C.clearance.cheap D.clearance.cheap (m.mono ?_)
  rintro _ h j rfl σ i
  rw [packet,packet,board_apply,board_apply,base_congr e,y_congr e,dock_same _ _ _ _ e]
  have g : Pas.hpGet (mainTile z) j = ifst (cellActor (z:=z) j) := by
    unfold cellActor; standardize; rfl
  rw [g] at h
  exact sky_col _ _ _ (fun _ => dock_col _ _ _ _ _ h _) _

variable [PlaceAPI]

theorem insert_pull (l : Low s) (m : Move)
    (e : C.row = D.row) (g : pull m C.gamma = D.gamma) :
    C.insert s * z.poolMotion s m = z.poolMotion s m * D.insert s := by
  have b := Bid.badge (z.sticker_poolMotion l m).badge
  refine ((C.bid l).mul b).eq (b.mul (D.bid l)) (fun _ _ _ => ?_)
  rw [dock_pull,g,base_congr e,y_congr e,dock_same _ _ _ _ e]

theorem insert_eq (l : Low s)
    (e : C.row = D.row) (g : C.gamma = D.gamma) :
    C.insert s = D.insert s := by
  refine (C.bid l).eq (D.bid l) (fun _ _ _ => ?_)
  rw [g,base_congr e,y_congr e,dock_same _ _ _ _ e]

variable [Rails] {l : Low s} {x : z.High.Pt} {y : (z.Pool s).Pt}

theorem insert_fray (k : (z.express l).Link x y)
    (e : C.row = D.row)
    (m : MostTiles (fun b => ∀ i, C.gamma i b = D.gamma i b)) :
    C.insert s y = D.insert s y := by
  obtain ⟨X,_,p,_⟩ := (z.roofTube_ticket l).mp k
  have c (B : Course z) : (z.Pool s).Projects
      ((z.main.poolHigh s hiSlot).map (B.pilot.move X)) (B.insert s y) :=
    B.clearance.outbound_projects l p
  have h := c C
  rw [pilot_congr e m] at h
  exact h.eq.symm.trans (c D).eq

theorem insert_amend (k : (z.express l).Link x y) (m : Move)
    (e : C.row = D.row)
    (g : MostTiles (fun b => ∀ i, pullPole m (C.gamma i) b = D.gamma i b)) :
    C.insert s (z.poolMotion s m y) = z.poolMotion s m (D.insert s y) := by
  let P := pack z D.duet (pull m C.gamma)
  have r : P.row = D.row := by unfold P row; rw [duet_pack]
  have f : P.gamma = pull m C.gamma := gamma_pack ..
  rw [← insert_fray k r (g.mono fun b h i => by rw [f,pull_apply,h])]
  exact congrArg (· y) (insert_pull l m (e.trans r.symm) f.symm)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Course
