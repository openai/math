module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan

/-! # Observe twice at once -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed
open Shape _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} (r s : Reed S)
  (h : (s.level : ℕ∞) ≤ r.level) {A : R.Alg}

abbrev pairSpace := pb (r.base ≫ S.forget h) s.base

def joinAct : Reframe r.level (S.zeroInput (r.pairSpace s h)) where
  act a x ha := ⟨(r.act.act a x.val.1 ha,
    s.act.act (Actor.lower h a) x.val.2 (ha.lower _)), by
      erw [Space.comp_app,r.e.act,s.e.act]
      exact (ha.forget_act ..).trans (congrArg (ha.lower h).act x.property)⟩
  app_act _ _ _ := rfl
  act_one _ := Subtype.ext (Prod.ext (r.act.act_one _) (by
    exact (s.act.act_congr (map_one _) rfl).trans (s.act.act_one _)))
  map_act φ a x ha := Subtype.ext (Prod.ext (r.act.map_act ..)
    ((s.act.map_act ..).trans (s.act.act_congr (Actor.lower_map ..).symm rfl)))
  act_mul a b x ha hb := Subtype.ext (Prod.ext (r.act.act_mul _ _ _ ha hb)
    ((s.act.act_congr (map_mul ..) rfl).trans (s.act.act_mul _ _ _ (ha.lower _) (hb.lower _))))


lemma joinLeft_equivariant :
    (r.joinAct s h).Equivariant r.act (pb.fst _ _) :=
  Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => rfl)

def together : Reed S :=
  ⟨r.level,_,pb.fst _ _ ≫ r.base,r.joinAct s h,(r.joinLeft_equivariant ..).trans r.e⟩

def jointLeft : (r.together s h).Map r :=
  ⟨pb.fst _ _,r.joinLeft_equivariant ..,fun _ => (S.forget_refl _).symm⟩

def jointRight : (r.together s h).Map s :=
  ⟨pb.snd _ _,⟨h,fun _ => rfl, fun _ _ _ => rfl⟩,fun x => x.property.symm⟩

lemma jointSquare :
    IsPullback (r.jointLeft s h).f (r.jointRight s h).f
      (r.base ≫ S.forget h) s.base :=
  pb.isPullback ..

variable {r s} {D : Setting R}

def jointScan (p : Scan D r) (q : Scan D s) : Scan D (r.together s h) where
  pick i d := ⟨(p.pick i d,q.pick i d),by rw [comp_app,p.base,q.base,S.forget_forget]⟩
  base _ _ := p.base ..
  map _ _ _ := Subtype.ext (Prod.ext (p.map ..) (q.map ..))
  reframe _ _ _ _ := Subtype.ext (Prod.ext (p.reframe ..)
    ((s.act.act_congr (Actor.lower_lower ..) rfl).trans (q.reframe ..)))
  shift _ _ _ := Subtype.ext (Prod.ext (p.shift ..) (q.shift ..))

  lc i y := by
    convert (p.lc i y.val.1).inter (q.lc i y.val.2) using 1
    ext d
    exact ⟨fun e => by
      have k := Prod.mk.inj (congrArg Subtype.val e)
      exact k,
      fun e => Subtype.ext (Prod.ext e.1 e.2)⟩

def raw (S : Shape R) (l : ℕ) : Reed S :=
  ⟨l,_,𝟙 _, S.atlasAct _, (S.atlasAct _).equivariant_id⟩

def rawScan (D : Setting R) (S : Shape R) (l : ℕ) : Scan D (raw S l) where
  pick i _ := (S.forget le_top).app i.x
  base _ _ := rfl
  map _ _ _ := (Space.Hom.naturality ..).symm
  reframe _ _ _ ha := (ha.forget_act ..).symm
  shift _ _ _ := rfl
  lc _ _ := isOpen_const

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed
