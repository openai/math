module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch.SmithGreen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
public import OAI.NumberTheory.Langlands.AG.GD.Mob

/-!
# Lifting arches

To construct a roof compatible with arbitrary points and arrows
on the choice space (with no geometry assumed there!), use
lifts along charts, and compare such lifts on a space of
arrows between charts.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch

open Langlands
open Langlands.AG Space _root_.CategoryTheory Portico Crewed Shape

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {U : Space R.k}
  {M : Model O T} {src : U ⟶ M.space}
  (P : Arch M O' T' src)

variable {N : Model O' T'}

def CleanLift (N : Model O' T') : Prop :=
  ∀ {W : Space R.k} (c : W ⟶ U), Charted W → NormalP W →
    IsOpenMap (ptMap (c ≫ src)) →
    ∃! l, l ≫ N.map = c ≫ P.tgt

open Reframe in
-- As Bed.actor_cart
lemma cart (N : Model O' T') : N.gdMap.Cart := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A a b h h'
    have ha : Actor.lower le_rfl a.actor = Actor.lower le_rfl b.actor :=
      congrArg Arrow.actor h
    exact Arrow.ext h' ((Actor.lower_refl _).symm.trans (ha.trans (Actor.lower_refl _)))
  · intro A a x h
    change a.src = N.map.app x at h
    refine ⟨⟨x, a.actor, ?_⟩, Arrow.ext h.symm (Actor.lower_refl _), rfl⟩
    rw [← N.equivariant.inputs, ← h]
    exact a.fits

private lemma et_open {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y} (e : Etale f) :
    IsOpenMap (ptMap f) :=
  e.smooth.flat.isOpenMap e.smooth.locallyFinitePresentation

private lemma tgt_open {k : Type} [Field k] {X : Space k} {G : GD X}
    (s : IsOpenMap (ptMap G.src)) : IsOpenMap (ptMap G.tgt) := by
  let e : G.arr ≅ G.arr :=
    ⟨G.inv, G.inv, by ext; exact GD.twiceInv _, by ext; exact GD.twiceInv _⟩
  rw [show ptMap G.tgt = ptMap G.src ∘ ptMap e.hom from funext fun x => by
    rw [Function.comp_apply, ←ptMap_comp, show e.hom ≫ G.src = G.tgt by ext; exact G.src_inv _]]
  have : IsIso e.hom := ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩
  exact s.comp (et_open (OpenImm.of_isIso _).etale)

local notation "G" => M.gd.restrict src

variable {P} {X Y : Space R.k}

/-- Factor an edge with endpoints in chart images through the universal family.
The base is clean and dominant onto an open part. -/
lemma through [ChartedAPI R.k] [LandAPI S] (hm : M.Nice) (i : X ⟶ U) (j : Y ⟶ U)
    (hi : PQPChart (i ≫ src)) (hj : PQPChart (j ≫ src)) {A} (x : X A) (y : Y A)
    (a : (G).arr A) (e : (G).Edge a (i.app x) (j.app y)) :
    ∃ (W : Space R.k), Charted W ∧ NormalP W ∧
    ∃ (s : W ⟶ X) (t : W ⟶ Y) (b : W ⟶ (G).arr),
      IsOpenMap (ptMap ((t ≫ j) ≫ src)) ∧
      b ≫ (G).src = s ≫ i ∧ b ≫ (G).tgt = t ≫ j ∧
      ∃ w, s.app w = x ∧ t.app w = y ∧ b.app w = a := by
  let d := pb.snd (i ≫ src) M.gd.src
  let f := d ≫ M.gd.tgt
  let W := pb (j ≫ src) f
  let s : W ⟶ X := pb.snd .. ≫ pb.fst ..
  let t : W ⟶ Y := pb.fst ..
  let g : W ⟶ M.gd.arr := pb.snd .. ≫ d
  obtain ⟨ha, o⟩ := (LandAPI.fresh M.act).toAiry.arr hm.charted
  have et : Etale g := (hj.etale.pb_snd f).comp (hi.etale.pb_snd _)
  have sq : (t ≫ j) ≫ src = g ≫ M.gd.tgt := (Category.assoc ..).trans (pb.condition ..)
  let b : W ⟶ (G).arr :=
    { app := fun w => ⟨(s ≫ i).app w, (t ≫ j).app w, g.app w,
        w.val.2.2.symm, w.2.symm⟩
      naturality := fun _ _ => GD.Restrict.Arrow.ext
        ((s ≫ i).naturality ..) ((t ≫ j).naturality ..) (g.naturality ..) }
  refine ⟨W, hj.domain.charted.pb (hi.domain.charted.pb ha hm.charted _ _) hm.charted _ _,
    (LandAPI.normal M.act hm.charted hm.normal).etale et, s, t, b, ?_, rfl, rfl, ?_⟩
  · rw [sq, show ptMap (g ≫ M.gd.tgt) = ptMap _ ∘ ptMap g from funext (ptMap_comp _ _)]
    exact (tgt_open o).comp (et_open et)
  · have v := e.push (M.gd.restrictMap src)
    exact ⟨⟨(y, ⟨(x, a.val), v.src.symm⟩), v.tgt.symm⟩, rfl, rfl,
      GD.Restrict.Arrow.ext e.src.symm e.tgt.symm rfl⟩

lemma CleanLift.compatible [ChartedAPI R.k] [LandAPI S]
    (lift : P.CleanLift N) (hm : M.Nice) (i : X ⟶ U) (j : Y ⟶ U)
    (hi : PQPChart (i ≫ src)) (hj : PQPChart (j ≫ src))
    (p : X ⟶ N.space) (q : Y ⟶ N.space)
    (hp : p ≫ N.map = i ≫ P.tgt) (hq : q ≫ N.map = j ≫ P.tgt)
    {A} (x : X A) (y : Y A) {a} (e : (G).Edge a (i.app x) (j.app y))
    (d : N.gd.arr A) (hd : N.gdMap.arr.app d = P.map.arr.app a)
    (hs : N.gd.src.app d = p.app x) : N.gd.tgt.app d = q.app y := by
  obtain ⟨W, c, n, s, t, b, o, left, right, w, rfl, rfl, rfl⟩ := through hm i j hi hj x y a e
  have h : (b ≫ P.map.arr) ≫ (O'.reframe T').gd.src = (s ≫ p) ≫ N.map := by
    ext B z
    exact (P.map.src _).trans
      ((congrArg P.tgt.app (congrArg (·.app z) left)).trans
        (congrArg (·.app (s.app z)) hp).symm)
  let r := (cart N).sq.lift _ _ h
  have hr : r ≫ N.gdMap.arr = b ≫ P.map.arr := (cart N).sq.lift_fst _ _ h
  have hr' : r ≫ N.gd.src = s ≫ p := (cart N).sq.lift_snd _ _ h
  have he : r.app w = d := (cart N).sq.app_ext
    ((congrArg (·.app w) hr).trans hd.symm)
    ((congrArg (·.app w) hr').trans hs.symm)
  have eq : r ≫ N.gd.tgt = t ≫ q := by
    refine (lift _ c n o).unique ?_ (by ext B z; exact congrArg (·.app (t.app z)) hq)
    ext B z
    have step : N.gdMap.arr.app (r.app z) = P.map.arr.app (b.app z) :=
      congrArg (·.app z) hr
    exact (N.gdMap.tgt _).symm.trans
      ((congrArg _ step).trans ((P.map.tgt _).trans
        (congrArg _ (congrArg (·.app z) right))))
  rw [←he]
  exact congrArg (·.app w) eq

/-- Initial relation for lifting to the new model. -/
def Seed (P : Arch M O' T' src) (N : Model O' T') {A} (u : U A) (z : N.space A) : Prop :=
  N.map.app z = P.tgt.app u ∧ (IsUnit (M.param.val (src.app u)) ∨
    ∃ (X : Space R.k) (i : X ⟶ U) (p : X ⟶ N.space),
      PQPChart (i ≫ src) ∧ p ≫ N.map = i ≫ P.tgt ∧
      ∃ x, i.app x = u ∧ p.app x = z)

lemma unit_lift (P : Arch M O' T' src) (hn : N.Valid)
    {A} {u : U A} (h : IsUnit (M.param.val (src.app u))) :
    ∃! z, N.map.app z = P.tgt.app u := by
  apply hn.iso
  rw [O'.generic_eq T']
  exact (unit_iff _ _).mp (by rwa [P.baseVal])

lemma CleanLift.cover [ChartedAPI R.k] (lift : P.CleanLift N)
    (hm : M.Nice) (hn : N.Valid) {A} (x : U A) :
    FLocal A fun g => ∃ u z a, P.Seed N u z ∧ (G).Edge a u (U.map g x) := by
  have localize (q : M.space.Pt) :
      ∃ (W : Space R.k) (f : W ⟶ M.space),
        Etale f ∧ q ∈ Set.range (ptMap f) ∧
        ∀ {B} (w : W B) (v : U B), f.app w = src.app v →
        ∃ u z a, P.Seed N u z ∧ (G).Edge a u v := by
    by_cases hq : q ∈ M.param.sec.zeroSet
    · obtain ⟨W, i, s, h⟩ := P.chart hm.charted q hq
      obtain ⟨p, hp, -⟩ := lift i s.domain.charted (hm.normal.etale s.etale) (et_open s.etale)
      refine ⟨_, _, s.etale, h, ?_⟩
      intro B w v e
      refine ⟨i.app w, p.app w, ⟨i.app w, v, M.gd.id.app (src.app v),
        ⟨(M.gd.src_id _).trans e.symm, M.gd.tgt_id _⟩⟩,
        ⟨?_, Or.inr ⟨W, i, p, s, hp, w, rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩
      exact congrArg (·.app w) hp
    · refine ⟨_, _, (openImm_onSet (M.param.sec.isClosed_zeroSet
        (QC.unit_isLine _).isBundle).isOpen_compl).etale,
        by rwa [range_ptMap_onSet], ?_⟩
      intro B w v e
      have unit : IsUnit (M.param.val (src.app v)) := by rw [←e, unit_iff]; exact w.2
      obtain ⟨z, hz, -⟩ := P.unit_lift hn unit
      exact ⟨v, z, _, ⟨hz, Or.inl unit⟩, (G).edge_id _⟩
  choose W f et range loc using localize
  have joint : FpqcJoint f := .of_flat_lfp (fun q => (et q).smooth.flat)
    (fun q => (et q).smooth.locallyFinitePresentation) (fun q => ⟨q, range q⟩)
  refine (joint (src.app x)).mono ?_
  rintro B g ⟨q, w, h⟩
  exact loc q w _ (h.trans (src.naturality ..).symm)

variable [ChartedAPI R.k] [LandAPI S]

lemma CleanLift.mob (lift : P.CleanLift N) (hm : M.Nice) (hn : N.Valid) :
    GD.Mob P.map N.gdMap (P.Seed N) where
  cover := lift.cover hm hn
  over r := r.1
  map := by
    intro A B g x z r
    refine ⟨(N.map.naturality ..).trans ((congrArg _ r.1).trans (P.tgt.naturality ..).symm), ?_⟩
    rcases r.2 with h | ⟨W, i, p, t, hp, w, rfl, rfl⟩
    · left; rw [src.naturality, ← M.param.map]; exact h.map g.hom
    · exact Or.inr ⟨W, i, p, t, hp, W.map g w, i.naturality .., p.naturality ..⟩
  agree := by
    intro A x y z z' a r r' e b hb hs
    by_cases h : IsUnit (M.param.val (src.app y))
    · exact (P.unit_lift hn h).unique
        ((N.gdMap.tgt _).symm.trans ((congrArg _ hb).trans (e.push P.map).tgt)) r'.1
    have h' : ¬ IsUnit (M.param.val (src.app x)) := by
      rwa [M.param.inv (e.push (M.gd.restrictMap src))]
    obtain ⟨_, i, p, hi, hp, _, rfl, rfl⟩ := r.2.resolve_left h'
    obtain ⟨_, j, q, hj, hq, _, rfl, rfl⟩ := r'.2.resolve_left h
    exact lift.compatible hm i j hi hj p q hp hq _ _ e b hb hs

lemma CleanLift.portico (lift : P.CleanLift N) (hm : M.Nice) (hn : N.Valid) :
    ∃ Q : Portico M N src, Q.Lifts P := by
  have := hn.charted.fpqcSheaf
  have : FpqcSheaf (Stage.trivial (O'.reframe T')).space := hn.layer.charted.fpqcSheaf
  obtain ⟨p, a, h, e, -⟩ := (lift.mob hm hn).lift (cart N)
  have hp {A} (u : U A) : N.map.app (p.app u) = P.tgt.app u :=
    congrArg (·.app u) h
  let Q : Portico M N src :=
    ⟨p, fun u => (congrArg O'.t.app (hp _)).trans (P.base u), a, P.cover⟩
  have eq : Q.top = P.top := Space.hom_ext (fun _ _ => Subtype.ext (hp _))
  refine ⟨Q, h, e, eq, ?_⟩
  ext A b : 1
  refine Reframe.Arrow.ext
    ((Q.topMap.src b).trans (by rw [eq]; exact (P.topMap.src b).symm)) ?_
  rw [Q.top_actor, P.top_actor]
  exact (Actor.lower_refl _).symm.trans
    (congrArg Reframe.Arrow.actor (congrArg (·.app ((M.embark src).arr.app b)) e))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch
