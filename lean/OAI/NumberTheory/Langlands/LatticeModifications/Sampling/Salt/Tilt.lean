module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Image
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.WingUp
public import OAI.NumberTheory.Langlands.AG.Cup.Shift

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open AG Space Wall Brackish _root_.CategoryTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}

open Set Wall.Shape

variable {P : Layer S} [NeZero P.level]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  {C : Coast D O σ d} {C' : Coast D P σ d} {ω : Brine D} {ν : D.Trace}
  {X Y : Space R.k} {H : GD X} {H' : GD Y}
  {f : X ⟶ O.sp} {g : Y ⟶ P.sp} {u : Y ⟶ X}
  (t : Scoop C ω ν) (t' : Scoop C' ω ν)
  {i : X ⟶ t.port.space} {j : Y ⟶ t'.port.space}

private lemma orchard
    (hs : Cup.Stage t.port.gd H i) (hd : DimLE X (S.overhead O.level))
    (e : i ≫ t.port.inc = f)
    {ι : Type} [Fintype ι] {b : ι → Badge S (baseAlg R.k)}
    (h : Orchard.Cover b (f ≫ O.spBase)) (z) :
    t.μ.cup.app H i [] z =
      ∑ k, ν (C.r.wingSample (b k) f z) / R.Haar.real (b k).stabilizer := by
  subst f
  rw [Category.assoc] at h
  exact t.rules.screen hs hd h.toOrchard h.sub z

variable [ChartDimAPI R.k] [S.BedAPI] [S.Canvas] [S.ChangeLaw]
  [AngleLaw R] [Ground.Basis R.toGround] [FlatAPI R.k] [ChowPointAPI R.k]
  [LocalDegreeAPI R.k] [ECyAPI R.k] [S.CanopyAPI] [RiseAPI R]

-- As in Wall.Shape.WingUp, here at stages over our ports.
private lemma tilt {p : P.Map O} (h : p.Reads C'.r C.r)
    (sq : IsPullback g u p.sp f)
    (st : S.Stand (f ≫ O.spBase))
    (hx : Cup.Stage t.port.gd H i) (hy : Cup.Stage t'.port.gd H' j)
    (xd : DimLE X (S.overhead O.level)) (yd : DimLE Y (S.overhead P.level))
    (ex : i ≫ t.port.inc = f) (ey : j ≫ t'.port.inc = g)
    (z : ECy X (S.overhead O.level)) :
    t'.μ.cup.app H' j [] ((p.spTether (S.forgetOp p.le)).app sq (S.overhead P.level) z) =
      t.μ.cup.app H i [] z := by
  have hd := S.forgetOp_degree p.le
  have rise := p.rises C.valid.layer C'.valid.layer (NeZero.pos _)
  have e : (g ≫ P.spBase) ≫ S.forget p.le = u ≫ f ≫ O.spBase := by
    rw [Category.assoc,p.spBase_comm, ← Category.assoc,sq.w,Category.assoc]
  obtain ⟨_,b,c⟩ := st.cover
  obtain ⟨ch,k⟩ := c.pull p.le
  have cov : Orchard.Cover b (g ≫ P.spBase) := by
    refine ⟨ch,?_⟩
    rintro _ ⟨y,rfl⟩
    simp_rw [← k]
    rw [← preimage_iUnion,mem_preimage,← ptMap_comp,e,ptMap_comp]
    exact c.sub (mem_range_self _)
  have sq' := pb.isPullback (S.forget p.le) (f ≫ O.spBase)
  let i := sq'.lift (g ≫ P.spBase) u e
  obtain ⟨m,a⟩ := rise.via sq hx.charted sq' i (sq'.lift_fst ..) (sq'.lift_snd ..)
  have w (y) :
      S.wingNumber (g ≫ P.spBase) ((p.spTether (S.forgetOp p.le)).app sq (S.overhead P.level) z) y =
      S.wingNumber (f ≫ O.spBase) z (u.app y) := by
    rw [a hd xd rfl, ← sq'.lift_fst (g ≫ P.spBase) u e,
      (S.whirLaw _).pull (st.whir_up sq') hy.charted m,st.wing_up sq',
      ← comp_app]
    exact congrArg (fun v => S.wingNumber (f ≫ O.spBase) z (v.app y)) (sq'.lift_snd ..)
  rw [orchard t' hy yd ey cov, orchard t hx xd ex c]
  refine Finset.sum_congr rfl fun j _ => congrArg (fun v => ν v / _) ?_
  ext a
  let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
  have land : p.sp.app (C'.r.lands (b j) a) = C.r.lands (b j) a := h _ _
  rw [Reading.sample,Reading.sample,← land,gather,gather,
      ← finsum_comp_equiv (RatFin.baseEquiv sq.flip (C'.r.lands (b j) a))]
  exact congrArg _ (finsum_congr fun y => w y)

private lemma shift (h : Spring C) (v : Floe C' C) :
    Cup.LocalShift t.μ t'.μ C.s.gd t.f C'.s.gd t'.f
      ((v.p.spTether (S.forgetOp v.p.le)).base v.square) 1 := by
  have rise := v.p.rises C.valid.layer C'.valid.layer (NeZero.pos _)
  refine ⟨(rise.valid (S.forgetOp_degree _)).base _, ?_, ?_⟩
  · intros _ _ _ _ _ _ _ _ _ sq _ hx _ xd en
    simpa only [← en,sub_sub_cancel] using
      rise.room.dim (sq.paste_horiz v.square) hx.charted xd
  intro _ _ _ _ _ _ _ sq _ hx hy xd yd _ z
  rw [one_mul]
  exact tilt t t' v.reads (sq.paste_horiz v.square)
    (Stand.screen_stage (hx.comp h.stage) xd)
    (hx.comp t.stage) (hy.comp t'.stage) xd yd
    (by rw [Category.assoc,t.image]) (by rw [Category.assoc,t'.image]) z

lemma tilt_area [Cup.API R.k] [CycleAPI R.k]
    [EulerAPI R.k] [CarrierAPI R.k]
    (h : Spring C) (v : Floe C' C)
    (hz : t'.z = (v.p.spTether (S.forgetOp v.p.le)).app v.square _ t.z)
    (ls : List C.s.gd.lineR) (len : ls.length = d) (port : ∀ l ∈ ls, l ∈ Cup.port _) :
    t.area ls = t'.area (ls.map (GD.linePull v.lift)) := by
  rw [Scoop.area,Scoop.area,hz, ← Cup.Tether.cap_base,
    (shift t t' h v).cup t.rules.valid t'.rules.valid
      ⟨t.stage,t.dim,by rw [len],port⟩ t'.stage v.lift (by omega) t.z,one_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
