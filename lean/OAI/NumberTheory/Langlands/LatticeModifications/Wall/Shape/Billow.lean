module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Matrices.Slant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RiserFiber

/-!
Shear adapted wings.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space Matrices Increment

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l] {A B : R.Alg}

local instance billowDraftGroup {m : ℕ∞} : Group (S.atlas m A) := inferInstanceAs (Group (S.Matrices _))

lemma lpBill : (0:ℕ∞) < l := by simpa using NeZero.pos l

def toe (y : S.atlas l A) : S.Matrices (R.Coord A) :=
  Matrices.map (JetRing.residue lpBill) y

lemma toe_nat (f : A ⟶ B) (y : S.atlas l A) :
    toe ((S.atlas l).map f y) = Matrices.map (core.map R.p f).hom.toRingHom (toe y) := by
  change Matrices.map _ (Matrices.map _ _) = _
  erw [toe, ← Matrices.map_comp, ← Matrices.map_comp]
  refine congrArg (fun s => Matrices.map s y) (RingHom.ext fun z => ?_)
  obtain ⟨z,rfl⟩ := JetRing.of_surjective z
  change JetRing.residue lpBill (JetRing.map _ _) = (core.map R.p f).hom.toRingHom (JetRing.residue lpBill _)
  rw [JetRing.map_of, JetRing.residue_of, JetRing.residue_of, WittVector.map_coeff]


set_option backward.isDefEq.respectTransparency.types false in
lemma toe_reedRise (z : R.meadow S.Rung A) :
    toe ((S.reedRise l).app z) = shear z := by
  change Matrices.map _ (Matrices.map _ (shear _)) = _
  rw [← Matrices.map_comp,map_shear]
  refine congrArg shear (funext fun i => ?_)
  simp [JetRing.residue_of]

variable (x : S.atlas l (baseAlg R.k))

def slipper (y : S.atlas l A) : S.Matrices (R.Coord A) := toe ((shoveIso x).inv.app y)

lemma slipper_nat (f : A ⟶ B) (y : S.atlas l A) :
    slipper x ((S.atlas l).map f y) =
     Matrices.map (core.map R.p f).hom.toRingHom (slipper x y) := by
  rw [slipper,(shoveIso x).inv.naturality,toe_nat]
  rfl

lemma slipper_crest (y : S.atlas l A) : (slipper x y).crest = (rung x).app y := by
  change (toe _).crest = decode ((shoveIso x).inv.app y) ∘ _
  generalize (shoveIso x).inv.app y = z
  obtain ⟨v,rfl⟩ := turn_surjective z
  erw [decode_turn, toe,crest_map]
  funext ⟨⟨b,e,i,j⟩,h⟩
  rw [Function.comp_apply, crest,matrix_block_turn,add_sub_cancel_left]
  change JetRing.residue lpBill (JetRing.of (raw _ _)) = _
  rw [JetRing.residue_of, ← WittVector.digit_zero_eq,digit_raw,dite_eq_left (NeZero.pos l)]
  rfl

lemma slipper_center : slipper x x = 1 := by
  change toe ((S.atlas l).map (fromBase _) (x⁻¹) * x) = _
  rw [fromBase_baseAlg,Space.map_id]
  refine (congrArg toe (inv_mul_cancel x)).trans ?_
  exact map_one _

def updraft (y : S.atlas l A) (z : R.meadow S.Rung A) : S.atlas l A :=
  y * (S.reedRise l).app z

lemma slipper_updraft (y : S.atlas l A) (z : R.meadow S.Rung A) :
    slipper x (updraft y z) = slipper x y * shear z := by
  rw [← toe_reedRise (l := l)]
  change toe (_ * (_ * _)) = _
  rw [← mul_assoc]
  exact map_mul _ _ _

section
omit [NeZero l]

lemma updraft_zero (y : S.atlas l A) : updraft y (fun _ => 0) = y := by
  have : (S.reedRise l).app (A := A) (fun _ => 0) = 1 := by
    change jet _ (rise 0) = _
    rw [rise_zero]
    exact map_one _
  erw [updraft,this,mul_one]

lemma updraft_inj (z : R.meadow S.Rung A) :
    Function.Bijective (fun y : S.atlas l A => updraft y z) :=
  (Equiv.mulRight _).bijective

lemma map_updraft (f : A ⟶ B) (y : S.atlas l A) (z : R.meadow S.Rung A) :
    (S.atlas l).map f (updraft y z) =
      updraft ((S.atlas l).map f y) ((R.meadow S.Rung).map f z) := by
  rw [updraft,updraft,(S.reedRise l).naturality]
  exact map_mul _ _ _

end

def sloped : Space R.k where
  obj A := { y : S.atlas l A // IsUnit (slipper x y).slope }
  map f y := ⟨(S.atlas l).map f y.1, by rw [slipper_nat,slope_map]; exact y.2.map _⟩
  map_id y := Subtype.ext ((S.atlas l).map_id y.1)
  map_comp f g y := Subtype.ext ((S.atlas l).map_comp f g y.1)

def slopedIncl : sloped x ⟶ S.atlas l := ⟨fun y => y.1, fun _ _ => rfl⟩

lemma sloped_open : IsAffine (sloped x) ∧ OpenImm (slopedIncl x) := by
  refine aff_open_of_unit _ reed_open.1 (fun e => Subtype.ext e)
    (fun {A} y => ⟨core.proj _ A (slipper x y).slope, fun {B} g => ?_⟩)
  have e : core.proj _ B (slipper x ((S.atlas l).map g y)).slope =
       g (core.proj _ A (slipper x y).slope) := by
    rw [slipper_nat,slope_map]
    exact ConcreteCategory.congr_hom (core.map_proj _ g) _
  rw [← e]
  exact ⟨by rintro ⟨z,h⟩; rw [← h]; exact z.2.map _,
          fun h => ⟨⟨_,core.isUnit_of_proj _ h⟩,rfl⟩⟩

def bill : Space R.k where
  obj A := { y : sloped x A // (rung x).app y.1 = fun _ => 0 }
  map f y := ⟨(sloped x).map f y.1, by
    change (rung x).app ((S.atlas l).map f _) = _
    rw [(rung x).naturality,y.2]
    exact funext fun _ => map_zero (core.map _ f).hom⟩
  map_id y := Subtype.ext ((sloped x).map_id y.1)
  map_comp f g y := Subtype.ext ((sloped x).map_comp f g y.1)

def billStart : bill x (baseAlg R.k) :=
  ⟨⟨x,by rw [slipper_center,slope_one]; exact isUnit_one⟩,by
    rw [rung,comp_app,reeds_center]; rfl⟩

def billSlot : bill x ⟶ sloped x := ⟨fun y => y.1, fun _ _ => rfl⟩

def billReed : bill x ⟶ R.meadow (S.Wing l) :=
  billSlot x ≫ slopedIncl x ≫ wing x

abbrev billow := R.meadow S.Rung ×ₛ bill x

def billowStart : billow x (baseAlg R.k) := (fun _ => 0, billStart x)

def billowEnter : billow x ⟶ sloped x where
  app y := ⟨updraft y.2.1.1 y.1, by erw [slipper_updraft,slope_mul_shear]; exact y.2.1.2⟩
  naturality f y := Subtype.ext (map_updraft f _ _).symm

def billowAtlas : billow x ⟶ S.atlas l := billowEnter x ≫ slopedIncl x

lemma billow_at : (billowAtlas x).app (billowStart x) = x := updraft_zero _

lemma billow_rung (v : billow x A) :
    (rung x).app ((billowAtlas x).app v) =
      (slipper x v.2.1.1).slant v.1 := by
  change (rung x).app (updraft _ _) = _
  erw [← slipper_crest, slipper_updraft, crest_mul_shear,slipper_crest,v.2.2]
  exact zero_add (M := S.Rung → R.Coord A) _

lemma billow_slant (v : billow x A) :
    (slipper x ((billowAtlas x).app v)).slant v.1 =
       (rung x).app ((billowAtlas x).app v) := by
  rw [billow_rung]
  change (slipper x (updraft _ _)).slant _ = _
  erw [slipper_updraft,slant_mul_shear]

instance : IsIso (billowEnter x) := by
  rw [Space.isIso_iff_bijective]
  intro T
  constructor
  · intro v w h
    have e : (billowAtlas x).app v = (billowAtlas x).app w := congrArg Subtype.val h
    have hv : IsUnit (slipper x ((billowAtlas x).app v)).slope := ((billowEnter x).app v).2
    have e' : v.1 = w.1 :=
      (slant_bijective hv).1 (by rw [billow_slant,e,billow_slant])
    refine Prod.ext e' (Subtype.ext (Subtype.ext ((updraft_inj w.1).1 ?_)))
    exact (congrArg (updraft _) e'.symm).trans e
  rintro ⟨y,hy⟩
  obtain ⟨z,hz⟩ := (slant_bijective hy).2 (slipper x y).crest
  obtain ⟨u,rfl⟩ := (updraft_inj z).2 y
  erw [slipper_updraft,slope_mul_shear] at hy
  refine ⟨(z,⟨⟨u,hy⟩,?_⟩),rfl⟩
  change (rung x).app u = _
  rw [← slipper_crest]
  change (slipper x (updraft u z)).slant z = (slipper x (updraft u z)).crest at hz
  erw [slipper_updraft,slant_mul_shear,crest_mul_shear] at hz
  exact (add_eq_right.mp hz.symm)

lemma billow_open : OpenImm (billowAtlas x) :=
  (OpenImm.of_isIso _).comp (sloped_open x).2

lemma billow_affine : IsAffine (billow x) := by
  obtain ⟨A,⟨e⟩⟩ := (sloped_open x).1
  exact ⟨A,⟨e ≪≫ (asIso (billowEnter x)).symm⟩⟩

lemma bill_open : OpenImm (billReed x) := by
  let d := slopedIncl x ≫ reeds x ≫ (S.linked l).inv
  let i := prod.lift (toPt _ ≫ R.meadowZero S.Rung) (𝟙 (R.meadow (S.Wing l)))
  have h : IsPullback (billSlot x) (billReed x) d i := by
    refine isPullback_of_app (hom_ext fun _ y => Prod.ext y.2 rfl)
      (fun _ _ _ e _ => Subtype.ext e) ?_
    intro A y z e
    exact ⟨⟨y,congrArg Prod.fst e⟩,rfl,congrArg Prod.snd e⟩
  exact ((sloped_open x).2.comp ((reeds_open x).comp (OpenImm.of_isIso _))).base h

/-- The adapted wing map. -/
def squall : billow x ⟶ R.meadow (S.Wing l) := prod.snd ≫ billReed x

lemma squall_start : (squall x).app (billowStart x) = fun _ => 0 := by
  change (wing x).app x = _
  rw [wing,comp_app,reeds_center]
  rfl

lemma squall_open : OpenImm (prod.lift (billowAtlas x ≫ rung x) (squall x)) := by
  refine (bill_open x).base (a := prod.snd) (c := prod.snd) ?_

  refine isPullback_of_app rfl ?_ ?_
  · intro A v w e h
    have e : v.2 = w.2 := e
    refine Prod.ext ((slant_bijective v.2.1.2).1 ?_) e
    rw [← billow_rung,e,← billow_rung]
    exact congrArg Prod.fst h
  intro A v w e
  obtain ⟨z,hz⟩ := (slant_bijective v.1.2).2 w.1
  exact ⟨(z,v),rfl,Prod.ext ((billow_rung ..).trans hz) e⟩

lemma wing_squall (v : billow x A)
    (h : (rung x).app ((billowAtlas x).app v) = fun _ => 0) :
    (wing x).app ((billowAtlas x).app v) = (squall x).app v := by
  have hv : v.1 = fun _ => 0 :=
    (slant_bijective v.2.1.2).1
      (((billow_rung ..).symm.trans h).trans (map_zero (slipper x v.2.1.1).slant).symm)
  change (wing x).app (updraft _ _) = _
  rw [hv,updraft_zero]
  rfl

def billowRise : R.meadow S.Rung ⟶ billow x :=
  prod.lift (𝟙 _) (toPt _ ≫ (ptIso _).hom ≫ ofPoint (billStart x))

lemma billow_rise (z : R.meadow S.Rung A) :
    (billowAtlas x).app ((billowRise x).app z) = (riser x).app z := rfl

lemma squall_rise (z : R.meadow S.Rung A) :
    (squall x).app ((billowRise x).app z) = fun _ => 0 := by
  have h : (billReed x).app (billStart x) = fun _ => 0 := squall_start x
  change (billReed x).app ((bill x).map (fromBase A) (billStart x)) = _
  rw [(billReed x).naturality,h]
  exact funext fun _ => map_zero (core.map _ _).hom

lemma wing_squall_zero (v : billow x A) :
    (wing x).app ((billowAtlas x).app v) = (fun _ => 0) ↔
      (squall x).app v = (fun _ => 0) := by
  constructor
  · intro h
    have := (billow_open x).mono
    rw [← app_injective _ ((billow_rise ..).trans (riser_of_wing x _ h)), squall_rise]
  · intro h
    have := (bill_open x).mono
    have e : v = (billowRise x).app v.1 :=
      Prod.ext rfl (app_injective (billReed x) (h.trans (squall_rise ..).symm))
    rw [e,billow_rise,riser_wing]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
