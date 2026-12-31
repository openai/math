module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Helm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bevel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tablet

/-!
Wing calibration at a singleton lease.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

section
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [Good (pt k)] [LocalDegreeAPI k]
variable {X U : Space k} [Good X] [Good U]
    {x : AbsOp X} {u : AbsOp U} {f : U ⟶ X}

lemma canvas_chart (c : Canvas x u f) (t : pt k ⟶ U) : ChartAt f t u x :=
  ⟨_, c.chain, c.openImm.isolatedAt t, LocalDegreeAPI.degree_open c.openImm _⟩

lemma lift_chart {Y V : Space k} [Good Y] [Good V]
    {p : Y ⟶ X} {p' : V ⟶ U} {f' : V ⟶ Y}
    (r : IsPullback f' p' p f) (z : Op p)
    {t : pt k ⟶ V} (c : ChartAt f (t ≫ p') u x) :
    ChartAt f' t (u.chain (z.base r)) (x.chain z) := by
  obtain ⟨g,rfl,h⟩ := c
  refine ⟨g.base r.flip,?_,(Op.cleanAt_base r.flip _ _).2 h⟩
  change (x.chain z).chain _ = (x.chain g).chain _
  rw [Op.chain_assoc _ _ _ (.of_good _) (.of_good _) (.of_good _) r.w,
      Op.chain_assoc _ _ _ (.of_good _) (.of_good _) (.of_good _) rfl]
  congr 1
  exact Op.interchange _ _ (.of_good _) (.of_good _) _ _ _

end

namespace Shape

variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
variable [R.Basis] [FlatAPI R.k] [Good (pt R.k)] [AngleLaw R]
variable [OpenSurjAPI R.k] [ChowPointAPI R.k] [LocalDegreeAPI R.k]
variable [S.WindowLaw] [S.Tidy] [TrimOrientLaws R]
variable {a t m l : ℕ} [NeZero m] [NeZero l]
variable [MarkerOrientation R.p R.k R.n R.E]
    [MarkerOrientationLaws R.p R.k R.n R.E]
    [LandmarkLaw R.p R.k R.n R.E] [DockOrientLaws R]

lemma stamp_degree {w : pt R.k ⟶ S.poles}
    (r : S.PortRange a t m) (hw : S.WithinCores w a) (h : S.Fits m l)
    (d : S.lease t h w (baseAlg R.k)) :
    localDegree (pb.snd _ (S.run h) ≫ wing d.val.2) ((ptIso _).hom ≫ ofPoint d)
      (S.stampClass t h w) ((R.meadowOp _).eval (ptClass _)) = 1 := by
  obtain ⟨x,ex⟩ := jet_surj h.right_pos d.val.2
  let y := (ptIso _).hom ≫ ofPoint d
  let b := S.board_isPullback t h w
  let D := y ≫ S.board t h w
  let p := S.bow t m w
  let u := S.tiller r hw D
  have uy : R.still m ≫ u = D := S.still_tiller r hw D
  have ex' : y ≫ pb.snd .. = (ptIso _).hom ≫ ofPoint (jet l x) := by
    rw [ex]; conv => lhs; unfold y; rw [Category.assoc]
    rw [ofPoint_comp]; rfl
  have e : D ≫ p = ((ptIso _).hom ≫ ofPoint (jet l x)) ≫ S.bridge h := by
    rw [← ex',Category.assoc y,Category.assoc y,← b.w]
    rfl
  have c : Catches x h (u ≫ p) := by
    intro A _ z
    have ct := S.tiller_catches r hw D z
    have j := congrArg (fun f => f.app (A:=A) ()) e
    have iv := congrArg ((S.bridge h).app) (map_jet ((ptIso _).hom.app (A:=A) ()) x l)
    exact ((j.trans iv) ▸ ct)
  let g := h.depth
  let sh := shaved_square x h _ c
  let L := (prod.fst : R.knob m ×ₛ S.crow g ⟶ _) ≫ u
  let v : _ ⟶ S.lease t h w := b.flip.lift (shaved x g) L sh.w
  have vr : v ≫ pb.snd .. = shaved x g := IsPullback.lift_fst ..
  have vl : v ≫ S.board t h w = L := IsPullback.lift_snd ..
  have sq : IsPullback v prod.fst (S.board t h w) u := by
    refine .of_right ?_ vl b.flip
    rwa [vr]
  let Z : pt R.k ⟶ R.knob m ×ₛ S.crow g := (ptIso _).hom ≫ ofPoint
    (((S.touch g).app loft.zero,(S.liftCrow g).app loft.zero) :
      (R.knob m ×ₛ S.crow g).obj (baseAlg R.k))
  have zp : Z ≫ S.perch g = S.loftOrigin l := by
    unfold Z; erw [Category.assoc,ofPoint_comp,perch_liftCrow]
    rfl
  have zl : Z ≫ prod.fst = R.still m := by
    unfold Z; erw [Category.assoc,ofPoint_comp]
    change (ptIso _).hom ≫ ofPoint ((S.touch g).app loft.zero) = _
    rw [touch_zero]
    exact Space.hom_ext fun _ a => ((R.still m).naturality ((ptIso _).hom.app a) ()).symm
  have zy : Z ≫ v = y := by
    refine b.hom_ext ?_ ?_
    · rw [Category.assoc,vl,← Category.assoc, zl, uy]
    · rw [Category.assoc,vr,ex',shaved,← Category.assoc,zp,
        loftOrigin,Category.assoc,ofPoint_comp,flight_zero]
  have fc := R.feed_canvas m
  have pc := S.perch_canvas g
  have : Good (teich R.p R.k R.n R.E m) := (R.tPin_canvas m).rep'.source
  have : Good (R.wheelhouse m) := fc.rep.source
  have := fc.rep'.source
  have := pc.rep.source
  have := pc.rep'.source
  have ship : Good (S.ship t m w) := (S.strong_passOrient r hw).rep.source
  have : Good (S.lease t h w) := ((S.sound_bridge h).rep.base b.flip).source
  have cu : ChartAt u (Z ≫ prod.fst) (R.dialOp m) (S.passOrient t m w) := by
    rw [zl]
    refine (canvas_chart fc _).comp ?_
    rw [still_feed]
    exact S.chartAt_till r hw D
  have sqop : ((S.bridgeOp h).base b.flip).base sq =
      (S.plumeOp g).base (prod.isPullback _ _).flip := by
    rw [Op.base_base]
    refine Eq.trans ?_ (shaved_standard x h _ c (by rw [← Category.assoc,uy]; exact e))
    exact base_parallel _ vr rfl _ _
  have cv := lift_chart sq ((S.bridgeOp h).base b.flip) cu
  rw [sqop] at cv
  let : WingIsolation R := AngleLaw.isolation
  let : MeadowLaw R.toGround := AngleLaw.meadow (R:=R)
  have ms := MeadowLaw.meadow (G:=R.toGround) (S.Wing l)
  have := ms.rep.source
  have f : ChartAt (pb.snd .. ≫ wing d.val.2) (Z ≫ v)
      (S.targetOrient t h w) (R.meadowOp _) := by
    refine (cv.follow ms).1 ?_
    rw [← Category.assoc v, vr,shaved,Category.assoc,← ex]
    refine (canvas_chart pc _).comp ?_
    rw [zp]
    exact (chartAt_localDegree ms).2 ⟨WingIsolation.span l m x,AngleLaw.wing_degree l m x⟩
  rw [zy] at f
  exact ((chartAt_localDegree ms).1 f).2

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
