module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Auger
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Compatible

/-!
# Pair transport across changes of frame
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open Sampling Duo

variable {f : Fan S} {e : Season f F} {T : Trait S} {N : Precision S}

open _root_.CategoryTheory AG Deck

variable {O : Layer S} {D : Setting R} {r : Reading D O}
variable {Y : Deck O S.Rung} {ct : Y.Activation r e.C}
  {P : Y.Spar} {hl : 0 < (O.level : ℕ∞)}


/-- The spar lifts animator changes of frame. -/
def Inflates (P : Y.Spar) (hl : 0 < (O.level : ℕ∞)) (f : Fan S) (T : Trait S)
    (N : Precision S) : Prop :=
  ∀ {A} (x : Y.space A) (w : S.inputs A) (a : S.Animator O.level A)
    (ok : a.Okay hl (f.gnat (Y.t.app x)) (T.adjust N (Y.t.app x) w)),
    ∃ p : P.space A, P.src.app p = x ∧ P.actor p = a.a ∧
      Y.map.app (P.tgt.app p) = O.lift _ a.a (Y.map.app x) ok.1 (T.allowed_adjust _ _ _) ∧
      Y.vec.app (P.tgt.app p) = gust hl f (Y.t.app x) a (Y.vec.app x)

structure Lit (T : Trait S) (N : Precision S)
    (ct : Y.Activation r e.C) : Prop where
  t : ct.t = e.t
  q : ∃ b, ct.q = T.adjust N (F.coord e.t) b

lemma t_nonunit (h : e.Active T N) : ¬ IsUnit (e.t : F.ring) := by
  intro u
  have z : (F.red e.t) = 0 := F.residue_eq_zero.mpr h.small
  have := u.map F.red.hom
  exact this.ne_zero z

lemma Inflates.active (lift : Inflates P hl f T N) (h : e.Active T N)
    (lit : Lit T N ct) {A : R.Alg} [PerfectRing A R.p] [IsLocalRing A]
    (φ : F.ring ⟶ A) (loc : IsLocalHom φ.hom)
    (x : Y.space A) (hx : proj A (Y.t.app x) = φ ct.t)
    {a : S.Actor O.level A} {q} (ha : a.Fits q) (eq : q = S.inputs.map φ ct.q)
    (w : Vec S A) :
    ∃ p : P.space A, P.src.app p = x ∧ P.actor p = a ∧
      (∃ hb, Y.map.app (P.tgt.app p) = O.lift _ a (Y.map.app x) ha hb) ∧
      Y.vec.app (P.tgt.app p) = gust hl f (Y.t.app x) (light a w) (Y.vec.app x) := by
  obtain ⟨b,hb⟩ := lit.q
  rw [lit.t] at hx
  have ct' : Y.t.app x = R.line.map φ (F.coord e.t) :=
    proj_inj (hx.trans ((proj_map ..).trans (congrArg φ (F.proj_coord _))).symm)
  rw [hb,T.map_adjust,← ct'] at eq
  subst q
  have nt : ¬ IsUnit (proj A (Y.t.app x)) := by
    rw [hx]; exact fun u => t_nonunit h (loc.map_nonunit _ u)
  obtain ⟨p,s,a,k,v⟩ := lift x _ _ (light_okay hl f T N nt ha w)
  exact ⟨p,s,a,⟨T.allowed_adjust _ _ _,k⟩,v⟩

lemma Inflates.compatible (lift : Inflates P hl f T N)
    (h : e.Active T N) (lit : Lit T N ct) :
    (stage e).Compatible ct P := by
  rintro d _ _ _ _ _ ⟨x,rfl,rfl,rfl⟩ ⟨y,rfl,rfl,site⟩ a ha act
  have yy : x.second.strings = y.second.strings :=
    congrArg (fun z => mate z true) site
  have arr := ct.arrived d x.x x.vec
  obtain ⟨w,hw⟩ := gust_site hl h yy ct.scene ha act
    ((ct.param d x.x x.vec).trans lit.t) _ arr.vec
  have eq : ct.q = S.inputs.map (𝟙 _) ct.q := (S.inputs.map_id _).symm
  obtain ⟨p,src,ap,⟨hb,ly⟩,vy⟩ := lift.active h lit (𝟙 _) ⟨fun _ u => u⟩
    _ (ct.param d x.x x.vec) (ha.lower le_top) eq w
  refine ⟨p,src,(ct.unique ..).unique ⟨?_,?_⟩ (ct.arrived ..),ap⟩
  · rw [ly,← act,x.x.pilot_act ct.scene ct.hq]
    exact arr.layer.lift ha ct.hq hb
  · rw [vy]
    exact hw

lemma connects_site (h : (stage e).Compatible ct P) {x y : Cradle e}
    (site : x.site = y.site) (d) :
    ∃ a, P.Connects (ct.pt d x.x x.vec) (ct.pt d y.x y.vec) a := by
  have eq : x.x.strings = y.x.strings := congrArg (fun z => mate z false) site
  obtain ⟨u,hu⟩ := Framed.exists_act eq
  obtain ⟨a,ha,rfl⟩ := (clutch _ ct.scene).changeActor_surj u
  exact ⟨_,h d x.has (by rw [site]; exact y.has) ha hu⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
