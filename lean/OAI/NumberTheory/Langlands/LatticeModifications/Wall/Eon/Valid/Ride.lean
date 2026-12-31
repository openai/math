module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Road
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pose.Sugar

/-!
# Reading a reel profile along a traffic rectangle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {q : Eon} {r : ℕ}
    (h : q.Valid S r) (c : S.Center)

private lemma pull_eq {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
    {f g : X ⟶ Y} (F : G.Map H f) (J : G.Map H g)
    (e : f = g) (a : F.arr = J.arr) (L : ELine H) :
    (L.pull F).cls = (L.pull J).cls := by
  subst g
  cases F; cases J; cases a; rfl

variable [ReelBase R]
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

lemma facet_price [S.PaneLaw] (j) : ∃ L : ELine (S.traffic 1),
    c1 L.val = S.enamelPrice j ∧
    (h.facet c.i j).cls = (L.pull (h.streetMap c)).cls := by
  obtain ⟨L,p,e⟩ := Shape.PaneLaw.pane j
  refine ⟨L,p,?_⟩
  let k : q.l ≤ q.l := le_rfl
  let a := h.fits.left (by decide) q.one_m
  let u := ((h.reed c.i Unit).focus_equivariant k).map
  rw [pull_eq _ (u.trans (S.runMap a)) (h.street_via c k a) (h.street_arr c k a)]
  rw [← EPic.pull_cls, EPic.pull_comp, EPic.pull_cls, e]

  let kk : 1 ≤ q.l := NeZero.pos q.l
  have via (A : R.Alg) (x : (h.reed c.i Unit).Y A) :
      Hom.app ((h.reed c.i Unit).focus k ≫ S.forget a.le) x =
        Hom.app ((h.reed c.i Unit).focus kk) x :=
    S.forget_forget ..
  exact pull_eq _ (u.trans (S.forgetMap a.le))
    (hom_ext via).symm
    (hom_ext fun _ _ => (Reframe.Arrow.ext (via ..) (Shape.Actor.lower_lower ..)).symm)
    (S.glimmerLine j)


variable [TrayAPI R.p R.k R.n R.E]
variable {X : Space R.k}
variable (t : EO.Profile (h.node c.i Unit).gd X)

structure Ride where
  P : c.Pose (h.height c.i) X
  upright : (t.post (h.streetMap c)).Rect P.traffic
  sideways : (t.post (h.tap c.i Unit)).Rect P.wing

omit [Orientation R.k] in
lemma ride {b} (rb : (t.post (h.roadMap c)).Rect b) :
    Nonempty (h.Ride c t) :=
  let ⟨P,u,v⟩ := h.rect_pose c t rb
  ⟨⟨P,u,v⟩⟩

namespace Ride

variable {h c t} (W : h.Ride c t)

lemma ice [S.PaneLaw] [ChernAPI R.k]
    {M} (hm : ∀ j, t.Plate (h.facet c.i j) (M j)) :
    W.P.Ice M := by
  intro j
  obtain ⟨L,p,f⟩ := h.facet_price c j
  obtain ⟨i⟩ := (ELine.cls_eq_iff ..).mp (((hm j).post (h.streetMap c) f).rect W.upright)
  exact (c1_iso ((EQC.forget _).mapIso i)).trans ((c1_pull L.val _).trans (by rw [p]))

omit [Orientation R.k] in
lemma cap {s} (e : t.Cut (h.node c.i Unit).cap s) :
    ptMap W.P.wing ⁻¹' (h.height c.i).cape R.p R.k R.σ Unit = s :=
  W.sideways.cut (palette.stable_cap _ _) (e.post _ (h.tap_cap ..))

variable [Zariski S.auxiliary]

omit [Orientation R.k] in
lemma decor : t.rest (h.decoration_steady c.i) = W.P.traffic ≫ Space.prod.snd := by
  let st : (S.traffic 1).Steady Space.prod.snd := rfl
  have eq : (EO.identity _).rest st = Space.prod.snd := (EO.identity _).cover_rest st
  rw [← eq, EO.Profile.Over.rest W.upright st]
  exact (t.post_rest st _ (h.streetMap c) rfl).symm

variable [BMLaws (Space R.k)] [CycleAPI R.k] [ReelLegend R]
  [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]
  [ReelTap R] [ReelTrim R]

lemma legend {s} (k : t.Cut (h.node c.i Unit).cap s) (e : c.Garnish)
    (x : S.Scroll c.i r) :
    t.act k (h.legend c.i e x) = Op.scale (W.P.sugar e)
      (SupOp.pull W.P.wing (W.cap k)
        (EO.op ((h.height c.i).petal R.p R.k R.σ x))) := by
  rw [h.legend_power, EO.act_tint, ← h.tap_petal, EO.Profile.act_pull,
    W.sideways.act (palette.stable_cap _ _) _ _, W.decor]

lemma title {s} (k : t.Cut (h.node c.i Unit).cap s) (e : c.Garnish)
    (x : S.Scroll c.i r) :
    SupOp.ink (t.act k (h.legend c.i e x)) =
      W.P.sugar e * A.pull W.P.wing
        (SupOp.ink (EO.op ((h.height c.i).petal R.p R.k R.σ x))) := by
  rw [W.legend, SupOp.ink_scale (k.closed (h.node ..).closed),
      SupOp.pull_ink ((h.height c.i).closed_cape ..) _ (W.cap k)]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Ride
