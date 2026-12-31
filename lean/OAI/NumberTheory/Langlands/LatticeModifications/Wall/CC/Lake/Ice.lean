module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Sway
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Spar

/-!
# Special fibre of graph closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

abbrev snow := X.farm.special.space ×ₛ R.meadow S.Rung

def thaws : snow X ⟶ air X :=
  prod.lift (prod.fst .. ≫ X.farm.spIncl) (prod.snd ..)

def iceSub : Subsp (snow X) :=
  (lake X).preimage (thaws X)

abbrev ice := (iceSub X).space

def melt : ice X ⟶ Y X :=
  (lake X).preimageMap (thaws X)

def snowProj : ice X ⟶ X.farm.special.space :=
  (iceSub X).ι ≫ prod.fst ..

def spPort : ice X ⟶ X.O.sp :=
  snowProj X ≫ X.farm.special.map

lemma melt_sq : IsPullback (melt X) (spPort X) (port X) X.O.spIncl := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A x y h _
    have e := congrArg Subtype.val h
    have l := congrArg Prod.fst e
    have r := congrArg Prod.snd e
    exact Subtype.ext (Prod.ext (Subtype.ext l) r)
  · rintro A x ⟨_,z⟩ h
    let y : X.P.sil.sp A := ⟨x.val.1, (congrArg X.O.t.app h).trans z⟩
    exact ⟨⟨(y,x.val.2),x.property⟩,rfl,Subtype.ext h⟩

variable {X}
lemma melt_zero (x : ice X A) :
    (time X).app ((melt X).app x) = (0 : R.Coord A) :=
  x.val.1.property

def sleet (x : ice X A) (a : S.Actor X.O.level A) (h : a.Fits 0) : snow X A :=
  (X.farm.special.act.act a x.val.1 h, stream (a.lead X.pos) x.val.2)

def chill (x : ice X A) (a : S.Actor X.O.level A) (h : a.Fits 0) : sway X A :=
  ⟨(melt X).app x,0,a.still,by
    have z := melt_zero x
    unfold Needle.Visits
    erw [z,f.gnat_zero,D.T.adjust_at_zero]
    exact h.okay_zero ..⟩

namespace Bridge

variable (b : Bridge X)

lemma sleet_eq {p : sway X A} {x : ice X A} (eq : p.y = (melt X).app x) :
    ∃ h : p.a.a.Fits 0,
      (thaws X).app (sleet x p.a.a h) = (blow b.k).app p := by
  obtain ⟨y,e,a,v⟩ := p
  change y = _ at eq
  subst y
  obtain ⟨h,r⟩ := b.k.special _ _ _ v (melt_zero x)
  refine ⟨h,Prod.ext r ?_⟩
  change _ = gust X.pos f ((time X).app ((melt X).app x)) a _
  erw [melt_zero,gust_sp]
  rfl

include b in
lemma sleet_mem (x : ice X A) (a : S.Actor X.O.level A) (h : a.Fits 0) :
    (iceSub X).mem (sleet x a h) := by
  change (lake X).mem _
  obtain ⟨_,e⟩ := b.sleet_eq (p:=chill x a h) (x:=x) rfl
  erw [e]
  exact b.preserves _

def act : Reframe X.O.level (S.zeroInput (ice X)) where
  act a x h := ⟨_,b.sleet_mem x a h⟩
  app_act _ _ _ := rfl
  map_act φ a x h := Subtype.ext <| Prod.ext
    (X.farm.special.act.map_act φ a x.val.1 h)
    (stream_map X.pos φ a x.val.2)
  act_one _ := Subtype.ext <| Prod.ext (X.farm.special.act.act_one _) (stream_one _ _)
  act_mul a c x h k := Subtype.ext <| Prod.ext
    (X.farm.special.act.act_mul a c x.val.1 h k)
    (stream_mul X.pos h c x.val.2)

lemma cool : b.act.Equivariant X.farm.special.act (snowProj X) :=
  Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => rfl)

def special : Special X.O where
  space := ice X
  input := S.zeroInput (ice X)
  map := spPort X
  act := b.act
  equivariant := b.cool.trans X.farm.special.equivariant

def deck : Deck X.O S.Rung where
  space := Y X
  map := port X
  vec := vec X
  special := b.special
  spIncl := melt X
  cart := melt_sq X

lemma valid : b.deck.Valid where
  layer := X.sound.layer
  charted := b.calm.charted
  proper := b.calm.proper
  iso := b.calm.iso
  dense := by
    refine b.calm.dense.mono ?_
    intro p; cases p with | point => exact id

def arr : pb (src X) (melt X) ⟶ b.special.gd.arr where
  app z := ⟨z.val.2,z.val.1.a.a,(b.sleet_eq (p:=z.val.1) z.property).choose⟩
  naturality _ _ := rfl

def spar : b.deck.Spar where
  space := sway X
  src := src X
  tgt := b.tgt
  time := by
    ext _ z : 2
    exact b.time_tgt z
  arr := b.arr
  arr_src := rfl
  arr_tgt := by
    ext _ z : 2
    exact Subtype.ext (b.sleet_eq (p:=z.val.1) z.property).choose_spec
  charted := b.smooth
  actor z := z.a.a
  natural _ _ := rfl
  special _ := rfl

end Bridge
end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
