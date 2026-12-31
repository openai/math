module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ChangeLaw.Change
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BreezeOp
public import OAI.NumberTheory.Langlands.AG.ECy.Cap

/-! Preservation of wing numbers under level raising. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open Langlands

open Langlands.AG Space _root_.CategoryTheory Set

variable {R : Roster} {S : Shape R} {l m : ℕ} [NeZero m] [NeZero l]

lemma riseOp_forget [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [Good (pt R.k)] [AngleLaw R] (h : (m : ℕ∞) ≤ l) :
    S.RiseOp h (S.forgetOp h) where
  degree := S.forgetOp_degree h
  eval := by intros; rw [Op.chain,(S.sound_forget h).eval]

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [S.BedAPI] [S.Canvas] [S.ChangeLaw]
  {X Y : Space R.k} {f : X ⟶ S.atlas m} {g : Y ⟶ S.atlas l} {u : Y ⟶ X}

lemma Stand.whir_up (st : S.Stand f)
    {h : (m : ℕ∞) ≤ l} (s : IsPullback g u (S.forget h) f) :
    S.Whir g := by
  have hy := (S.bed _).charted.pullback st.charted (S.bed _).charted s
  let v := closure (range (ptMap f))
  obtain ⟨a,ea⟩ := st.charted.reduced.exists_red_lift f (show range _ ⊆ v from subset_closure)
  have t := pb.isPullback (S.forget h) ((S.atlas m).red v).ι
  have hi := (ChangeLaw.shift h).thin (S.weight m).valid (S.weight l).valid t st.closure_thin
  obtain ⟨b,eb⟩ : ∃ b, b ≫ pb.fst (S.forget h) ((S.atlas m).red v).ι = g :=
    ⟨t.lift g (u ≫ a) (by rw [Category.assoc,ea,s.w]),t.lift_fst ..⟩
  subst g
  exact (Stand.raw hi).whir.back hy (.of_comp (st.whir.fin.base s.flip))

variable [AngleLaw R] [Ground.Basis R.toGround] [FlatBasic R.k] [ChowPointAPI R.k]
  [LocalDegreeAPI R.k] [ECyAPI R.k]

lemma Stand.wing_up (st : S.Stand f)
    {h : (m : ℕ∞) ≤ l} (s : IsPullback g u (S.forget h) f)
    (z : ECy X (S.overhead m)) (y) :
    S.wingNumber g (ECy.cap ((S.forgetOp h).base s) (S.overhead l) z) y =
    S.wingNumber f z (u.app y) := by
  have w := st.whir_up s
  have d := (ChangeLaw.shift h).dim s st.charted st.dim rfl
  have hr := (Canvas.pqp (S := S) l).rep (S.bed _).charted (S.forget h)
  obtain ⟨U,a,ha,e⟩ := st.charted.atlas
  have t := pb.isPullback u a
  have hb := ha.base (hr.base s) t
  obtain ⟨x,rfl⟩ := hb.charted.exists_ratPt_lift w.charted
    (y := y) (f := pb.fst u a) (by rw [t.range_ptMap]; exact e _)
  have := ha.good
  have := hb.good
  have p := t.paste_horiz s
  rw [(S.whirLaw l).chart w hb, ECy.eval_cap st.charted w.charted (hr.base s) d
        ((S.forgetOp_degree h).base s) ha t, Op.base_act]
  have eq : u.app ((pb.fst u a).app x) = a.app ((pb.snd u a).app x) := by
    rw [← comp_app,t.w]; rfl
  refine (S.wing_degree_raise h _ p.flip (spot x) ((w.chart hb).iso x) _).trans ?_
  rw [spot_comp,eq,(S.whirLaw m).chart st.whir ha]
  rw [← comp_app, p.w]
  rfl


variable [S.CanopyAPI] [RiseAPI R]
  {D : Setting R} {O P : Layer S} [NeZero O.level] [NeZero P.level]

lemma rise_rated {r : Reading D O} {s : Reading D P} {ν μ η}
    (lo : r.Rated ν μ) (hi : s.Rated ν η) (ho : O.Valid) (hp : P.Valid)
    {p : P.Map O} (h : p.Reads s r) :
    Cup.Shift μ η (p.spTether (S.forgetOp p.le)) 1 := by
  have d := p.rises ho hp (NeZero.pos _)
  have hd := S.forgetOp_degree p.le
  refine ⟨d.valid hd, ?_, ?_, ?_⟩
  · intros _ _ _ _ _ _ _ e hx hx' en
    simpa only [← en,sub_sub_cancel] using d.room.dim e hx hx'
  · exact fun hx => hx.stable.preimage p.sp_equivariant.map
  intro X Y f g u sq hx hy z
  have e : (g ≫ P.spBase) ≫ S.forget p.le = u ≫ f ≫ O.spBase := by
    rw [Category.assoc,p.spBase_comm, ← Category.assoc,sq.w,Category.assoc]
  have st := Stand.screen ho hx
  obtain ⟨_,b,c⟩ := st.cover
  obtain ⟨ch,k⟩ := c.pull p.le
  have cov : Orchard.Cover b (g ≫ P.spBase) := by
    refine ⟨ch,?_⟩
    rintro _ ⟨y,rfl⟩
    simp_rw [← k]
    rw [← preimage_iUnion,mem_preimage,← ptMap_comp,e,ptMap_comp]
    exact c.sub (mem_range_self _)
  have t := pb.isPullback (S.forget p.le) (f ≫ O.spBase)
  let i := t.lift (g ≫ P.spBase) u e
  obtain ⟨m,a⟩ := d.via sq hx.charted t i (t.lift_fst ..) (t.lift_snd ..)
  have w (y) :
      S.wingNumber (g ≫ P.spBase) ((p.spTether (S.forgetOp p.le)).app sq _ z) y =
      S.wingNumber (f ≫ O.spBase) z (u.app y) := by
    rw [a hd hx.dim rfl, ← t.lift_fst (g ≫ P.spBase) u e,
      (S.whirLaw _).pull (st.whir_up t) hy.charted m,st.wing_up t,
      ← comp_app]
    exact congrArg (fun v => S.wingNumber (f ≫ O.spBase) z (v.app y)) (t.lift_snd ..)
  rw [hi.orchard ch hy cov.sub,one_mul,lo.orchard c.toOrchard hx c.sub]
  refine Finset.sum_congr rfl fun j _ => congrArg (fun v => ν v / _) ?_
  ext a
  let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
  have land : p.sp.app (s.lands (b j) a) = r.lands (b j) a := h _ _
  rw [Reading.sample,Reading.sample,← land,gather,gather,
      ← finsum_comp_equiv (RatFin.baseEquiv sq.flip (s.lands (b j) a))]
  exact congrArg _ (finsum_congr fun y => w y)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
