module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.GaleProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.AirDay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Rind

/-!
# Harvesting cells
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open Crewed
namespace Ordnance

private lemma grows_iso {G : Ground} {O : Job G} {X Y : O.Lift} {Z : X.job.Lift}
    (e : Y = X.trans Z) :
    ∃ (f : Y.space ⟶ X.space) (u : Y.space ≅ Z.space),
      f ≫ X.map = Y.map ∧ u.hom ≫ Z.map = f := by
  subst Y
  exact ⟨Z.map, Iso.refl _,rfl,rfl⟩

variable [AirAPI S] [LiftAPI R.toGround]

lemma cellar_harvest (A : Ordnance S) (O : Layer S) :
    (A.cellar O).Harvest where
  climate X := X.nice.climate
  control := by
    intro (X : A.Cell O)
    refine (X.nice.controls X.loose).mono (fun _ => id) ?_
    intro Z _ h
    obtain ⟨Y,e,y,t⟩ := X.nice.layer.model h
    obtain ⟨f,u,s,q⟩ := grows_iso e
    obtain ⟨a,b,rfl,l⟩ := y.toValid.exists_map X.nice.toValid (f := .refl O) rfl s
    let k : X.Arrow ⟨Y,y,t,X.high⟩ := ⟨b,by rw [l]; rfl,a⟩
    exact ⟨_, k.farmMap, u, k.move l,rfl,q⟩

variable {A : Ordnance S} [ChartedAPI R.k] [LandAPI S]

omit [AirAPI S] [LiftAPI R.toGround] in
lemma Cell.Arrow.eq_of_layer {X : A.Cell O} {Y : A.Cell P}
    {a b : X.Arrow Y} (e : a.layer = b.layer) : a = b := by
  rcases a with ⟨a,_⟩
  rcases b with ⟨b,_⟩
  obtain rfl : a = b := X.nice.toValid.uniq_rise Y.nice.toValid e
  rfl

lemma cellar_filtered (h : A.Holds O) : (A.cellar O).Filtered where
  id X := ⟨.refl _,rfl, Cell.Arrow.transplant_refl⟩
  comp := by
    rintro _ _ _ _ _ ⟨b,hb,rfl⟩ ⟨a,ha,rfl⟩
    exact ⟨a.trans b,show (a.trans b).layer = _ from by
      erw [Cell.Arrow.layer_trans,ha,hb,Layer.Map.refl_trans],
      a.transplant_trans b⟩
  uniq := by
    rintro _ _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    rw [Cell.Arrow.eq_of_layer (ha.trans hb.symm)]
  inhabited := by
    obtain ⟨X,-,x,t⟩ := h.valid.any_model A.T A.N
    exact ⟨⟨X,x,t,h.high⟩⟩
  upper X Y := by
    obtain ⟨Z,z,t,⟨a,ha,q⟩,b,hb,r⟩ :=
      X.nice.join_loose Y.nice X.loose Y.loose (.refl O) rfl
    exact ⟨⟨Z,z,t,h.high⟩,cellar_below.mpr ⟨⟨a,by rw [ha]; rfl,q⟩,ha⟩,
      cellar_below.mpr ⟨⟨b,by rw [hb]; rfl,r⟩,hb⟩⟩

variable [HarvestAPI S] [CrownAPI S] [ClimateAPI S] [DeltaAPI R.toGround]
  [GD.TileAPI R.k] [PermitAPI S] [HeightTransportAPI R.k]

lemma cellar_policy (h : A.Holds O) (g : O.Gilded) :
    (A.cellar O).Policy := by
  refine (cellar_harvest ..).policy (cellar_filtered h) (fun _ => A.positive)
    (fun X => X.nice.day g) ?_
  rintro X Y _ ⟨a,e,rfl⟩
  refine Y.nice.permit_transfer g X.nice a.map a.equivariant a.unit g ?_ _
  rw [show a.map.layer = _ from e]
  exact fun _ _ => Function.surjective_id

variable [AscendAPI S]

private lemma prove_body (r : Rind S) (p : 1 ≤ A.floor)
    (g : ∀ {O : Layer S}, A.Holds O → O.Gilded) : A.Body where
  high := p
  root _ o := root_ready o _ _
  policy h := cellar_policy h (g h)
  width X _ hw := X.farm.special.hrz_gilded (g X.holds) hw
  access X := X.nice.access (g X.holds)
  shift {O P} f X e v := by
    obtain ⟨Y,y,t,b,rfl,a,u⟩ := X.nice.toPolarized.pull_loose v f e X.loose
    let Z : A.Cell P := ⟨Y,y,t,X.high.trans (by exact_mod_cast b.layer.le)⟩
    exact ⟨Z,⟨b,e,a⟩,rfl,fun _ h =>
      y.positive_pulled (g Z.holds) X.nice b a e (g X.holds) u h⟩
  uniq := Cell.Arrow.eq_of_layer
  rise f _ e h m s := by
    obtain ⟨Y,y,t,a,rfl,b,-⟩ := m.pull_loose h.valid f e s
    exact ⟨⟨Y,y,t,h.high⟩,a,rfl,b⟩
  uniq_rise := by intro O P _ Y _ _ m; exact m.toValid.uniq_rise Y.nice.toValid
  rig_transfer {X Y} a :=
    Y.nice.permit_transfer (g Y.cell.holds) X.nice a.map a.equivariant a.unit
      (g X.cell.holds) (a.reads.lift Y.nice.layer X.nice.layer) _
  tiny X J l := by
    obtain ⟨Y,_,⟨a,e,rfl⟩,d,hd⟩ := r.tiny (cellar_harvest ..)
      (fun Z => Z.nice.day (g X.holds)) X J l
    exact ⟨_,a,e,d,hd⟩
  split X d e hd he := by
    obtain ⟨Y,_,⟨a,f,rfl⟩,-,c,hc,h⟩ := r.split (cellar_harvest ..) X d e hd he
    have t (D) : a.transplant.fee (RealCoeff.of D) = RealCoeff.of (a.stamp D) :=
      VDivR.pull_of ..
    obtain ⟨l,k,b⟩ := parts_integral (Y.nice.day (g X.holds)) (d := a.stamp d)
      (e := a.stamp e) (c := c) (fun y => by erw [h,t,t,y.eval_of,y.eval_of])
    exact ⟨_,a,f,c,l,k,hc,b⟩

lemma eventually_body (r : Rind S) : ∀ᶠ A in S.ordHigh, A.Body := by
  filter_upwards [S.eventually_ge 1,
    (tendsto_floor S).eventually (CrownAPI.eventually_gilded (S := S))]
    with _ p g
  exact prove_body r p fun h => g h.valid h.high

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
