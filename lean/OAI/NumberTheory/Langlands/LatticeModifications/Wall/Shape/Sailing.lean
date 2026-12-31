module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Traffic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedMotion

/-!
# Port action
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

def Safe (t m : ℕ∞) {Y : Space R.k} (f : Y ⟶ S.poles) : Prop :=
  ∃ a, S.PortRange a t m ∧ S.WithinCores f a

variable (t m)

abbrev mast (f : Y ⟶ S.poles) (i : R.I) := f ≫ S.hallSlot _ i

def portSlot (f : Y ⟶ S.poles) (i : R.I) :
    S.port t m f ⟶ uBranch.over t m (S.mast f i) where
  app d := ⟨(d.val.1.1 i,d.val.2),congrFun (congrArg Prod.fst d.property) i⟩
  naturality _ _ := rfl

abbrev ensign (f : Y ⟶ S.poles) (i : R.I) :=
  S.portSlot t m f i ≫ uBranch.tagKey ..

variable {S t m}
lemma port_slot_ext {d d' : S.port t m f A} (hy : d.val.2 = d'.val.2)
    (hk : ∀ i, (S.portSlot t m f i).app d = (S.portSlot t m f i).app d') :
    d = d' := by
  have h := congrArg Prod.snd (d.property.trans ((congrArg _ hy).trans d'.property.symm))
  exact Subtype.ext (Prod.ext (Prod.ext (funext fun i => congrArg (·.val.1) (hk i)) h) hy)

lemma port_ext {d d' : S.port t m f A}
    (hx : (S.shore t m f).app d = (S.shore t m f).app d')
    (hy : d.val.2 = d'.val.2)
    (hk : ∀ i, (S.ensign t m f i).app d = (S.ensign t m f i).app d') :
    d = d' :=
  port_slot_ext hy fun i => uBranch.over_ext (congrFun (congrArg Prod.fst hx) i) (hk i) hy

namespace Safe
variable (s : S.Safe t m f) (a : (S.traffic m).arr A) (d : S.port t m f A)
    (e : (S.traffic m).src.app a = (S.shore t m f).app d)

lemma range : S.PortRange s.choose t m := s.choose_spec.1

lemma mast_bound (i : R.I) : marked.MapsBounded (S.mast f i) s.choose :=
  fun _ y => s.choose_spec.2 y i

include e
lemma start : (R.taxi _).src.app ((S.bell m).app a) =
    (S.foot m).app ((S.shore t m f).app d) := a.property.trans (congrArg _ e)

def ply (i : R.I) : uBranch.over t m (S.mast f i) A :=
  uBranch.move (s.range i) (s.mast_bound i) (S.room m i)
    ((S.bell m).app a i) ((S.portSlot t m f i).app d) (congrFun (start a d e) i)

def portSail : S.port t m f A :=
  ⟨((fun i => (s.ply a d e i).val.1,d.val.1.2),d.val.2),
    Prod.ext (funext fun i => (s.ply a d e i).property)
      (congrArg Prod.snd d.property)⟩

lemma shore_portSail : (S.shore t m f).app (s.portSail a d e) = (S.traffic m).tgt.app a :=
  show (S.steer m).act _ _ (start a d e) = _
  from (S.steer m).act_congr rfl e.symm

end Safe

def portSail (S : Shape R) {f : Y ⟶ S.poles} (s : S.Safe t m f) :
    (S.traffic m).Action (S.shore t m f) where
  act := s.portSail
  app_act := s.shore_portSail
  act_map φ a d e :=
    port_slot_ext rfl (fun i => (uBranch.map_move (s.range i) (s.mast_bound i) (S.room m i)
      ((S.bell m).app a i) ((S.portSlot t m f i).app d) (congrFun (Safe.start a d e) i) φ).symm)
  act_id x d e :=
    port_slot_ext rfl (fun i => uBranch.move_refl (s.range i) (s.mast_bound i) (S.room m i)
      ((S.portSlot t m f i).app d) ((S.foot m).app x i) (congrFun (Safe.start _ _ e) i))
  act_comp a b d h e :=
    port_slot_ext rfl (fun i => uBranch.move_follow (s.range i) (s.mast_bound i) (S.room m i)
      ((S.bell m).app a i) ((S.portSlot t m f i).app d) (congrFun (Safe.start _ _ e) i)
      ((S.bell m).app b i) (congrFun (S.steer m |>.link _ _ h) i) _ _)

lemma portSail_snd (s : S.Safe t m f) (a : (S.traffic m).arr A) (d) (e) :
    ((S.portSail s).act a d e).val.2 = d.val.2 := rfl

lemma portSailSlot (s : S.Safe t m f) (a : (S.traffic m).arr A) (d) (e) (i : R.I)
    {k : ℕ} (r : MarkRange (S.profile i).word k t m)
    (hf : marked.MapsBounded (S.mast f i) k) :
    (S.portSlot t m f i).app ((S.portSail s).act a d e) =
      uBranch.move r hf (S.room m i) ((S.bell m).app a i)
        ((S.portSlot t m f i).app d) (congrFun (Safe.start a d e) i) := rfl

lemma Safe.shift (s : S.Safe t m f) (a : (S.traffic m).arr A) (d : S.port t m f A)
    (e : (S.traffic m).src.app a = (S.shore t m f).app d) (i : R.I) :
    isoJet.CanShift t ((S.bell m).app a i) ((isoJet.tgt ..).app ((S.ensign t m f i).app d)) :=
  uBranch.canShift (s.range i) (s.mast_bound i) (S.room m i) _
    ((S.portSlot t m f i).app d) (congrFun (Safe.start a d e) i)

lemma ensign_portSail (s : S.Safe t m f) (a : (S.traffic m).arr A) (d) (e) (i : R.I) :
    (S.ensign t m f i).app ((S.portSail s).act a d e) =
      isoJet.castAfter ((S.ensign t m f i).app d) ((S.bell m).app a i)
        (s.shift a d e i) := rfl

variable (ht : t ≤ t') (hm : m ≤ m') (g : Y' ⟶ Y) (eq : g ≫ f = f')

lemma ensign_portMap (i : R.I) (d : S.port t' m' f' A) :
    (S.ensign t m f i).app ((S.portMap ht hm g eq).app d) =
    (isoJet.lower ht).app ((S.ensign t' m' f' i).app d) := rfl

lemma portSail_portMap (s : S.Safe t m f) (s' : S.Safe t' m' f') :
    (S.portSail s').Equivariant (S.portSail s) (S.descendTrimMap hm)
      (S.portMap ht hm g eq) where
  over _ := rfl
  act {A} a d e := by
    refine port_ext ?_ ?_ (fun i => ?_)
    · rw [← comp_app,portMap_shore,comp_app,GD.Action.app_act,GD.Action.app_act,GD.Map.tgt]
    · have snd (x : S.port t' m' f' A) :
          ((S.portMap ht hm g eq).app x).val.2 = g.app x.val.2 := rfl
      rw [snd,portSail_snd,portSail_snd,snd]
    · rw [ensign_portMap,ensign_portSail,ensign_portSail]
      exact isoJet.lower_castAfter _ _ _ ht (S.throttle_mono hm) _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
