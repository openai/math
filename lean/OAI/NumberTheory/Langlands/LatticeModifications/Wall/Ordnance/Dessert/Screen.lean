module

public import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Fog
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate

/-!
Uniqueness up to transformation: equal projections of the two port inputs
give a canonical arrow between them; it projects to an arrow on raw data.
Lift that arrow to the layer. That the arrow lands at the correct point
can be checked on geometric points, where it holds because one can transfer
inspectors across such arrows while keeping their badge match.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

private def liftTransform {k : Type} [CommRing k] {X Y Z : Space k}
    {G : GD X} {H : GD Z} {f : Y ⟶ Z} {a b : X ⟶ Y}
    {u : GD.Map G (H.restrict f) a} {v : GD.Map G (H.restrict f) b}
    (t : GD.Transform (u.trans (H.restrictMap f)) (v.trans (H.restrictMap f))) :
    GD.Transform u v where
  obj := {
    app x := ⟨a.app x, b.app x, t.obj.app x, t.edge x⟩
    naturality _ _ := GD.Restrict.Arrow.ext (a.naturality ..) (b.naturality ..)
      (t.obj.naturality ..) }
  edge _ := ⟨rfl,rfl⟩
  natural d := GD.Restrict.Arrow.ext (u.src d).symm (v.tgt d) (t.natural d)

open Shape Lamp Canal

variable {A : Ordnance S} {m n : ℕ} {t : Trait T}
  {M : Model (.plain S m) A.T} {U : Space R.k} {src : U ⟶ M.space}
  {P : Arch M (.plain T n) t src} {dot : Bows S T}
  {X : Space R.k} {G : GD X} {Y : A.Rig} {ω : X ⟶ Y.M.special.space}
  {O : Layer T} {p : Scan A.D O.reed}

variable {anchor : GD.Map G Y.M.special.gd ω}
    {w w' : X ⟶ M.port src} {h h' : X ⟶ O.sp}
    {δ : GD.Map G (M.foyer src) w} {δ' : GD.Map G (M.foyer src) w'}
    {g : GD.Map G O.spAct.gd h} {g' : GD.Map G O.spAct.gd h'}
    (l : Relief P dot anchor p δ g) (r : Relief P dot anchor p δ' g')
    (k : Backlit A P dot)
include l r k

lemma hinge :
    ∃ t : GD.Transform δ δ', ∀ {C} (x : X C), (t.obj.app x).val.actor = 1 := by
  obtain ⟨a,ea,t⟩ := l.back
  obtain ⟨b,eb,u⟩ := r.back
  obtain rfl := k.uniq (Y := Y)
    (Layer.Map.eq_plain (f := a.layer) (g := b.layer) (ea.trans eb.symm))
  have i := t.trans u.symm
  exact ⟨liftTransform (.ofEq i.obj i.arr),fun _ => rfl⟩

omit r in
lemma badge [ClearSky R]
    {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (x : X (CommAlgCat.of R.k K)) :
    ∃ i j d, Meets dot i j ∧ Y.M.special.map.app (ω.app x) = Y.r.pick i d ∧
      faces P.recipient (P.sp.app (w.app x)) j := by
  have pos : 0 < (Y.O.level : ℕ∞) := lt_of_lt_of_le zero_lt_one (k.body.pos Y.cell)
  let y := Y.M.special.map.app (ω.app x)
  obtain ⟨i,e⟩ := visible ((S.pad pos ⊤).app (Y.O.spBase.app y))
  have yi : Y.O.spBase.app y = (S.forget le_top).app i.x := by
    rw [e,forget_pad]
  obtain ⟨d,hd⟩ := Y.r.surj i y yi
  obtain ⟨c,run,pair⟩ := k.runs
  have b : faces M ((M.gate src).app (w.app x)) i := by
    obtain ⟨f,_,b⟩ := l.back
    have e' := congrArg (fun m => m.app x) b.obj
    simp only [comp_app] at e'
    rw [e']
    unfold faces Special.base
    rw [comp_app,← comp_app f.special.map,f.special.over]
    exact (f.layer.reed.base y).trans (by rw [yi]; exact S.forget_forget ..)
  obtain ⟨j,s,jw⟩ := run.special _ i b
  exact ⟨i,j,d,(pair s).imp_right And.right,hd.symm,jw⟩

variable [ClearSky R]

lemma edge_geo
    {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (x : X (CommAlgCat.of R.k K)) {a}
    (e : (M.foyer src).Edge a (w.app x) (w'.app x)) (ha : a.val.actor = 1) :
    O.spAct.act _ (h.app x) (((rawMap P).arr.app a).fits.lower l.low) = h'.app x := by
  obtain ⟨i,j,d,m,b,f⟩ := badge l k x
  obtain ⟨c,hc,hcc,mc⟩ := k.swivel a ha i j m
  have fc : faces P.recipient (P.sp.app (w'.app x)) (hc.actInspector j) := by
    have edge := e.push (rawMap P)
    refine edge.tgt.symm.trans (Eq.trans ?_ (hc.forget_act ..).symm)
    exact (T.atlasAct _).act_congr hcc.symm (edge.src.trans f)
  have low : Actor.lower l.low ((rawMap P).arr.app a).actor = Actor.lower le_top c := by
    rw [← hcc]; exact Actor.lower_lower ..
  exact (O.spAct.act_congr low (l.bows x i j d m b f)).trans
    ((p.reframe j d c hc).trans (r.bows x i _ d mc b fc).symm)


lemma Relief.unique [ChartedAPI R.k] (v : O.reed.Valid) :
    Nonempty (GD.Transform g g') := by
  obtain ⟨t,ht⟩ := hinge l r k
  let down := (rawMap P).trans (T.forgetMap l.low)
  let u := t.post down
  let f : X ⟶ O.spAct.gd.arr := {
    app x := ⟨h.app x,_,(u.obj.app x).fits⟩
    naturality φ x :=
      have e := congrArg Reframe.Arrow.actor (u.obj.naturality φ x)
      Reframe.Arrow.ext (h.naturality ..) e
  }
  have tgt : f ≫ O.spAct.gd.tgt = h' := by
    refine geo_ext (f := O.spBase) v.chart (fun e => v.etale e) ?_ ?_
    · ext C x : 1
      have e := u.edge x
      refine (O.equivariant_spBase.act ..).trans (Eq.trans ?_ (e.tgt.trans (r.base x).symm))
      exact (T.atlasAct _).act_congr rfl ((l.base x).trans e.src.symm)
    · intro _ _ _ _ _ x
      exact edge_geo l r k x (t.edge x) (ht x)
  refine ⟨f, fun x => ⟨rfl,congrArg (fun m => m.app x) tgt⟩, ?_⟩
  intro _ d
  apply Reframe.Arrow.ext (g.src d).symm
  change (g'.arr.app d).actor * _ = _ * (g.arr.app d).actor
  rw [l.actor,r.actor]
  exact congrArg Reframe.Arrow.actor (u.natural d)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
