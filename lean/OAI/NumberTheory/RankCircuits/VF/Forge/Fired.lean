/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Ash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot}
variable [PlaceAPI]

variable {p : Pair} {X : Wind z} {Y : Flurries z p}
variable {Z : Core z} {R : Wind z} {T : Flurries z p}

/-- Rounded outcome of some run. -/
def Fired (X : Wind z) (Z' : Core z) :=
  ∃ p Y Z R T, Run p X Y Z R T ∧
    ∃ u : dial.Pick, u.Minimizes (strike Z R) ∧ Z.round u = Z'

theorem Fired.kindled (h : Fired X Z) : Kindled X Z := by
  obtain ⟨_,_,_,_,_,r,_,k,rfl⟩ := h
  exact r.kindled k

open Grain in
theorem strike_pick {I : NSA.Obj.{0}} [Testable I] (W : I → Core z) (R : I → Wind z)
    (lw : Legal W) (lr : Legal R) :
    ∃ u : I → dial.Pick, Legal u ∧ ∀ j, (u j).Minimizes (strike (W j) (R j)) := by
  obtain ⟨a,_,ha⟩ := Flag.grains lw
  obtain ⟨b,_,hb⟩ := Flag.grains lr
  obtain ⟨c,_,hc⟩ := Flag.grains (x := fun j => bump (W j)) (by legal)
  refine Grain.choose_pick _ _ (fun i => dial ∪ (a i ∪ (b i ∪ c i)))
    (fun _ => subset_union_left) ?_
  intro i _ _ ht
  unfold strike
  rw [((((hb i).mono subset_union_left).mono subset_union_right).mono subset_union_right).ceil ht,
    (((ha i).mono subset_union_left).mono subset_union_right).ceil ht,
    ((((hc i).mono subset_union_right).mono subset_union_right).mono subset_union_right).ceil ht]

variable [SQ.Soundness] [SQ.VFSweep]

theorem fire {I : NSA.Obj.{0}} [Testable I] (X : I → Wind z) (lx : Legal X) :
    ∃ Z : I → Core z, Legal Z ∧ ∀ j, Sleet (X j) → Fired (X j) (Z j) := by
  let p : Pair := ⟨fun _ => low0, fun _ => low0_low⟩
  obtain ⟨Y,ly,y⟩ := exists_frost low0_low X lx
  obtain ⟨W,R,lw,lr,r⟩ := sweep p X (fun j _ => Y j) lx (fun _ => ly)
  obtain ⟨u,lu,k⟩ := strike_pick _ _ lw lr
  refine ⟨fun j => (W j).round (u j),by legal, fun j x => ?_⟩
  obtain ⟨_,q⟩ := r j x (fun _ => y j)
  exact ⟨_,_,_,_,_,q,_,k j,rfl⟩

variable [SQ.Tight]

theorem fuse {t} (l : Low s) (m : Low t) (x : Sleet X)
    {F F'} (f : Frost s X F) (f' : Frost t X F') :
    ∃ Z, Kindled X Z ∧ Ash s F Z ∧ Ash t F' Z := by
  let p : Pair := ⟨Bool.rec s t, Bool.rec l m⟩
  let Y : Flurries z p := Bool.rec F F'
  obtain ⟨W,R,lw,lr,r⟩ := sweep (I:=fixed Unit) p (fun _ => X) (fun _ => Y) (by legal)
    (fun _ => by legal)
  obtain ⟨T,q⟩ := r (std ()) x (Bool.rec f f')
  obtain ⟨u,-,k⟩ := strike_pick _ _ lw lr
  exact ⟨_,q.kindled (k (std ())),q.ash _ false,q.ash _ true⟩

/-- A fired core forecasts at *every* low slot. -/
theorem Fired.forecast (h : Fired X Z) {o : Output z} (l : Low s)
    (port : z.vf.Portrait s Z (o.Y s)) :
    ∃ F, Forecast X o s F := by
  have k := h.kindled
  obtain ⟨Y,-,y⟩ := exists_frost l (I:=fixed Unit) (fun _ => X) (by legal)
  let y' := y (std ())
  obtain ⟨p,_,_,_,_,r,u,_,rfl⟩ := h
  obtain ⟨W,c,a,b⟩ := fuse l (p.low false) k.sleet y' (r.frost false)
  have e := k.glue c (p.low false) (r.ash u false) b
  exact y'.forecast k.sleet (ash_forward l e port a)

end OAI.NumberTheory.RankCircuits.VF.Forge
