module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.AdmissionTicket
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Soundings
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Broad
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Breeze
import OAI.NumberTheory.Langlands.MeadowIso
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reindex

/-!
# Bare level raising
-/

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O : Layer S}

namespace LiteralRaise

variable (O) {l : ℕ} (h : (O.level : ℕ∞) ≤ l)

def upstairs : Layer S where
  level := l
  space := pb O.base (S.forget h)
  t := pb.fst .. ≫ O.t
  base := pb.snd ..
  lift q a x ha hq := ⟨(O.lift q _ x.val.1 (ha.lower h) hq, ha.act x.val.2), by
    change O.base.app (O.lift ..) = _
    erw [O.base_lift, x.property]
    exact (ha.forget_act h x.val.2).symm⟩
  t_lift _ _ _ _ _ := O.t_lift ..
  base_lift _ _ _ _ _ := rfl
  map_lift f q a x ha hq := Subtype.ext (Prod.ext
    ((O.map_lift ..).trans (O.lift_congr rfl (Actor.lower_map ..).symm rfl))
    (ha.map_act ..))
  lift_one q x hq := Subtype.ext (Prod.ext
    ((O.lift_congr rfl (map_one _) rfl).trans (O.lift_one _ _ hq))
    (Actor.Fits.act_one ..))
  lift_mul q a b x ha hb hq := Subtype.ext (Prod.ext
    ((O.lift_congr rfl (map_mul ..) rfl).trans (O.lift_mul q _ _ _ (ha.lower _) (hb.lower _) hq))
    (ha.act_mul ..))

def down : (upstairs O h).Map O where
  e := 1
  le := h
  map := pb.fst ..
  t _ := (R.ram_one _).symm
  base x := x.property
  lift _ _ _ _ _ := rfl

variable {O} {D : Setting R}

def highPick (r : Reading D O)
    {A : R.Alg} [PerfectRing A R.p] (x : Inspector S A) (d : D.Stone) :
    (upstairs O h).sp A :=
  ⟨⟨((r.pick x d).val, (S.forget le_top).app x.x),
    (r.base x d).trans (S.forget_forget ..).symm⟩, (r.pick x d).property⟩

lemma high_ext {A : R.Alg} {x y : (upstairs O h).sp A}
    (e : (down O h).sp.app x = (down O h).sp.app y)
    (b : (upstairs O h).spBase.app x = (upstairs O h).spBase.app y) :
    x = y :=
  Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val e) b))

def read (r : Reading D O) : Reading D (upstairs O h) where
  pick := highPick h r
  base _ _ := rfl
  map f x d := high_ext h (r.map f x d) ((S.forget le_top).naturality f _).symm
  reframe x d a ha := by
    refine high_ext h ?_ (ha.forget_act ..).symm
    refine Eq.trans ?_ (r.reframe x d a ha)
    exact Subtype.ext (O.lift_congr rfl (Actor.lower_lower ..) rfl)
  shift x d j := high_ext h (r.shift x d j)
    (congrArg (S.forget le_top).app (Inspector.smul_x j x))
  lc x y := by
    refine isOpen_iff_forall_mem_open.mpr fun d e => ?_
    change highPick h r x d = y at e
    subst y
    exact ⟨_,fun _ g => high_ext h g rfl,r.lc x (r.pick x d),rfl⟩
  surj x y e := by
    obtain ⟨d,z⟩ := r.surj x ((down O h).sp.app y) (y.val.property.trans <|
      (congrArg (S.forget (down O h).le).app e).trans (S.forget_forget ..))
    exact ⟨d,high_ext h z e.symm⟩

lemma square : IsPullback (down O h).map (upstairs O h).base O.base (S.forget h) :=
  pb.isPullback ..

lemma reads (r : Reading D O) : (down O h).Reads (read h r) r := fun _ _ _ _ => rfl

lemma square' : IsPullback (down O h).map (upstairs O h).forget O.forget
    (prod.map (𝟙 _) (S.forget h)) := by
  refine isPullback_of_app (hom_ext fun _ x => Prod.ext rfl x.property)
    (fun _ _ _ e f => Subtype.ext (Prod.ext e (congrArg Prod.snd f : _)))
    (fun _ x y e => ⟨⟨(x,y.2),congrArg Prod.snd e⟩,rfl,Prod.ext (congrArg Prod.fst e : _) rfl⟩)

variable [ChartDimAPI R.k] [CourtyardAPI R.k]

lemma valid [MiniEtaleAPI R.k] (o : O.Valid) : (upstairs O h).Valid := by
  have low := S.atlas_pqp O.level
  have high := S.atlas_pqp l
  refine ⟨o.charted.pullback high.charted low.charted (square h), ?_, ?_⟩
  · intro _ _ hu
    exact (o.tiny.base o.charted (R.line_pqp.prod low).charted
      (R.line_pqp.prod high).charted (square' h) hu).etale
  · exact o.iso.base (square' h)

variable [ChartedNormalizationAPI R.k]

omit [ChartDimAPI R.k] in
lemma normal_prod {ι : Type} [Fintype ι] {X Y : Space R.k} {p : Y ⟶ X}
    {q : Y ⟶ R.meadow ι}
    (sq : IsPullback p q (toPt _) (toPt _)) (x : Charted X) (n : NormalP X) :
    NormalP Y := by
  let Z := (R.unitFlat ι).perfection R.p
  let e : R.meadow ι ⟶ Z := R.meadowPerf ι
  have right : IsPullback (toPt _) e (𝟙 _) (toPt _) :=
    IsPullback.of_vert_isIso ⟨by subsingleton⟩
  have t := sq.paste_vert right
  rw [Category.comp_id] at t
  refine NormalP.of_iso (t.isoIsPullback _ _ (prod.isPullback X Z)) (n.prod_smooth R.p x ?_)
  exact (CourtyardAPI.layout (OpenImm.of_isIso (𝟙 _))).2.1

variable [MiniEtaleAPI R.k]

public theorem run (root : Model.Admission) : Model.LiteralOn R := by
  intro S D O r o pos l hl
  have h : (O.level : ℕ∞) ≤ l := by exact_mod_cast hl
  have vp := valid h o
  refine ⟨upstairs O h, read h r, down O h, rfl, vp, rfl, reads h r, square h, ?_⟩
  intro T M x
  let f := down O h
  have e : f.e = 1 := rfl
  have sq := M.reindex_square f e
  refine ⟨_,M.reindexMap f e,rfl,sq,M.reindex_equivariant f e,?_,?_,
    fun m => m.reindex f e⟩
  · have y := (root M x).1.reindex f e vp (((f.broad vp o e).base sq.flip).isOpenMap)
    obtain ⟨_,a⟩ := x.ample
    exact ⟨vp,y.charted,⟨_,a.base sq⟩,y.proper.universallyClosed,y.iso,y.dense⟩
  · have : NeZero O.level := ⟨pos.ne'⟩
    have : NeZero l := ⟨(pos.trans_le hl).ne'⟩
    have t := (sq.paste_vert (square h)).paste_vert
      (S.extraSquare h (1 : S.Matrices _))
    exact normal_prod t x.charted

end LiteralRaise
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
