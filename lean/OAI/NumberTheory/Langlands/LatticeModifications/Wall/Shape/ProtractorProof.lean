module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Protractor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Luster
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Dune
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Glint
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VFlare
import OAI.NumberTheory.Langlands.AG.Space.FiberSpot
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Twin
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Asphalt
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.QC.FreeRank

/-!
Marker verification auxiliary.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

namespace Shape

open Topology.Langlands


section Test
variable {k : Type} [Field k] [ChartedAPI k]
variable {Y T : Space k} {g : Y ⟶ T} {y : pt k ⟶ Y}

private theorem isolated_open (hy : PerfectQP Y) (ht : PerfectQP T)
    (hp : PerfectQP (pt k)) (h : IsolatedAt g y) :
    OpenImm (fiberBpt g y) := by
  have := hy.qcSepScheme
  have := ht.qcSepScheme
  obtain ⟨U,i,o,hi,e,s⟩ := restrict_fiber_spot ht.charted hp hy
    QcSepScheme.separated QcSepScheme.separated h
  exact hi.base (.flip (.of_right s e.symm (pb.isPullback ..).flip))

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [LocalDegreeAPI k]

variable [FlatBasic k] [ChowModelAPI k] [CycleAPI k]

omit [ChartedAPI k] in
private lemma read_open [Good Y] (hy : OpenImm y) (c : CH Y) (h : massAt (bpt y) c = 1) :
    (flatOp y).eval c = ptClass k := by
  have op : IsOpen ({bpt (𝟙 (pt k))} : Set (pt k).Pt) := by
    rw [Set.eq_univ_of_forall (s := {bpt (𝟙 (pt k))}) (fun z => (eq_basePt z).trans (eq_basePt _).symm)]
    exact isOpen_univ
  have im := hy.isOpenMap _ op
  rw [Set.image_singleton, ← bpt_comp] at im
  have r := LocalDegreeAPI.mass_eval (flatOp y) op im c
  rw [LocalDegreeAPI.degree_open hy, one_mul, Category.id_comp,h] at r
  rw [← push_id (x:= (flatOp y).eval c),
    massAt_push_hit (.id _) op (fun _ => (eq_basePt _).trans (eq_basePt _).symm)] at r
  obtain ⟨a,hc⟩ := ptClass_span.2 ((flatOp y).eval c)
  change a • ptClass k = _ at hc
  change ptDeg k (push (toPt _) _) = _ at r
  rw [show toPt (pt k) = 𝟙 _ from Subsingleton.elim .., push_id, ← hc, map_smul,
    ptDeg_ptClass, smul_eq_mul,mul_one] at r
  rw [← hc,r,one_smul]

variable [Good Y] [Good T]

private theorem measureSpot (hy : PerfectQP Y) (ht : PerfectQP T)
    (hp : PerfectQP (pt k)) (x : Y (baseAlg k)) (yx : y.app () = x)
    (p : pt k ⟶ T) (eq : y ≫ g = p) (iso : IsolatedAt g y)
    (c : CH Y) {b : CH T} {n} (hb : Duality b n) (h : localDegree g y c b = 1) :
    PlumbAt (Op.fromClass b p (ptClass _)) g x c := by
  subst p
  have hi := isolated_open hy ht hp iso
  have pq := hy.pb hp ht.charted g (y ≫ g)
  refine ⟨_,hi,hi.bsmooth.flat,pq,yx,?_⟩
  intro
  apply read_open hi
  rwa [localDegree_act hb] at h

end Test

section Finite

variable {k : Type} [Field k] [ChartDimAPI k] [IsAlgClosed k]

set_option backward.isDefEq.respectTransparency.types false in
omit [ChartDimAPI k] [IsAlgClosed k] in
private lemma ratSpot {X : Space k} (x : X (baseAlg k)) :
    bpt ((ptIso _).hom ≫ ofPoint x) = ratPt x := by
  simp [bpt,basePt,ratPt]

private lemma isolated_counts {X Y : Space k} (hx : PerfectQP X) (hy : PerfectQP Y)
    (f : X ⟶ Y) (x : X (baseAlg k))
    (hf : {z : X (baseAlg k) | f.app z = f.app x}.Finite) :
    IsolatedAt f ((ptIso _).hom ≫ ofPoint x) := by
  let T := {z : X (baseAlg k) | f.app z = f.app x} \ {x}
  have c : IsClosed (ratPt '' T) := by
    have : Finite T := hf.sdiff.to_subtype
    rw [Set.image_eq_range, Set.range_eq_iUnion]
    exact isClosed_iUnion_of_finite fun i => hx.charted.isClosed_ratPt i
  rw [IsolatedAt,ratSpot,ptMap_ratPt]
  refine ⟨_, c.isOpen_compl,
    fun ⟨z,h,e⟩ => h.2 (hx.charted.ratPt_injective e), ?_⟩
  intro y hy' e
  by_contra ne
  obtain ⟨z,h,j,m⟩ := hx.exists_ratPt
    (c.isOpen_compl.isLocallyClosed.inter
      (((hy.charted.isClosed_ratPt (f.app x)).preimage (continuous_ptMap f)).isLocallyClosed.inter
        (hx.charted.isClosed_ratPt x).isOpen_compl.isLocallyClosed))
    ⟨y,hy',e,ne⟩
  exact h ⟨z,⟨hy.charted.ratPt_injective ((ptMap_ratPt ..).symm.trans j),
    fun eq => m (congrArg ratPt eq)⟩,rfl⟩

end Finite

variable {R : Roster} (S : Shape R)

private theorem indication
    [S.DuneLaw] [S.Tidy] (A : R.Alg) [PerfectRing A R.p] :
    S.Indication A where
  lifts hl y := by
    obtain ⟨x,rfl⟩ := jet_surj hl y
    exact ⟨jet ⊤ x, forgetJet _ _⟩
  bridge h x := by
    rw [← comp_app, ← cross_bridge h S.fits_max le_top le_top,
      comp_app, bridge_top, lowerTrim_track]
  chain b i := (congrArg _ (b.pole_land i)).trans (b.mark i).land_steps
  aux b := by
    rw [b.pole_aux]
    simp only [run, comp_app, bridge_top]
    rfl
  moves b j := ⟨b.pole_smul j,b.mem_stabilizer j⟩
  skips b := b.pole_act
  relate := DuneLaw.relate
  covers := S.pole_surjective


private theorem ratios {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
    {X Y : Space k} {f : Y ⟶ X} {low : Op X.toPt} {high : Op Y.toPt} {through : Op f}
    {d : ℤ} (n : Sound low high through) (s : low.Strong d) :
    RatioSpec low high through :=
  ⟨n.base, n.rep, fun _ => ⟨fun h => (n.unique s ⟨n.base, n.rep, h⟩).symm,
    fun h => h ▸ n.eval⟩⟩

private theorem positive_volume [R.Valid] [S.OrbitLaw] (b : Badge S (baseAlg R.k)) :
    IsCO b.stabilizer ∧ 0 < R.Haar.real b.stabilizer :=
  let h := OrbitLaw.stabilizer b
  ⟨h, ENNReal.toReal_pos (h.isOpen.measure_pos _ ⟨_, b.stabilizer.one_mem⟩).ne'
    h.isCompact.measure_lt_top.ne⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [MarkerOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E]
  [ChartChow R.k] [Good (pt R.k)]


variable [S.TabletLaw] [S.Luster] [S.OrbitLaw] [R.Valid] [ChartDimAPI R.k] [ECyAPI R.k]

variable {l : ℕ} [NeZero l] {X : Space R.k}

private theorem one_unit {f : X ⟶ S.atlas l} (b : Badge S (baseAlg R.k))
    (hx : Cup.Thin (S.gd l) (S.overhead l) f) (hi : IrreducibleSpace X.Pt) (x)
    (e : b.low l = f.app x) :
    ∃! z, (S.rawDegree l).mass f z = 1 / R.Haar.real b.stabilizer := by
  obtain ⟨⟨c,t⟩,a⟩ := TabletLaw.valid hx hi b x e
  have hn := a c t
  have pos := (positive_volume S b).2
  refine ⟨c, hn, ?_⟩
  intro z hz
  change (S.rawDegree l).mass f z = _ at hz
  rw [← tablet_spans hx e t z] at hz ⊢
  rw [map_smul, hn, Rat.smul_def] at hz
  have : S.wingMoment f x z = 1 := by
    exact_mod_cast mul_right_cancel₀ (by positivity) (hz.trans (one_mul _).symm)
  rw [this,one_smul]


variable [S.River] [S.Store] [S.Tidy] [S.EchoLaw] [S.CruiseLaw] [S.PortLaw]
    [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]
    [MeadowQP R.toGround] [AngleLaw R] [TrimOrientLaws R]

variable [FlatAPI R.k] [ChowPointAPI R.k] [LocalDegreeAPI R.k] [CycleAPI R.k]
    [ChowModelAPI R.k] [R.Basis] [WingIsolation R] [RoomLaw R] [S.WindowLaw]
    [OpenSurjAPI R.k] [MarkerOrientationLaws R.p R.k R.n R.E]
    [LandmarkLaw R.p R.k R.n R.E] [DockOrientLaws R]

set_option backward.isDefEq.respectTransparency.types false in
private theorem azimuth (f : X ⟶ S.atlas l) (b : Badge S (baseAlg R.k))
    (hx : Cup.Thin (S.gd l) (S.overhead l) f)
    (hi : IrreducibleSpace X.Pt) (x) (e : b.low l = f.app x) : S.Azimuth f b where
  unit := one_unit S b hx hi x e
  begin_at := by
    let w := (ptIso _).hom ≫ ofPoint b.pole
    exact ⟨w,by simp [w], S.withinCores_pt w⟩
  reach a := by
    obtain ⟨q,v,-,-,g⟩ := ((Eon.high_valid S a).and (Eon.high_large l)).exists
    exact ⟨q,v,by exact_mod_cast g⟩
  all := by
    intro w ew a hw q v h
    have s := River.forget (S:=S) h
    let r := pb.isPullback (S.forget h) f
    have hy := course_thin s (S.forgetMap h) r hx
    obtain ⟨pq,di⟩ := S.cruise_lease v.safe hw v.fits
    refine
      { classifies := ?_
        counted := ?_
        volume := (b.ridge_volume v.safe hw v.fits ew).2
        raised_dim := hy.dim
        lease_dim := di
        orbit := thin_pqp hx
        raised := thin_pqp hy
        lease := pq
        raiseNorm := ratios (S.sound_forget h) (AngleLaw.atlas S l)
        sharedTest := ?_
        bridgeNorm := ratios (S.sound_bridge v.fits) (S.strong_trimOrient _) }
    · intro
      let N := (S.stampCount q.t v.fits w b : ℚ)
      let β := (S.forgetOp h).base r
      let m := S.overhead q.l
      obtain ⟨c,tc⟩ := Luster.existsAt hx e ew hw v h
      have u := (TabletLaw.every hx hi b x e w ew hw v h c).mp tc
      obtain ⟨d,ed,z,hz,hz'⟩ := tc
      have pd : PQPProper d := pqpp_finite_through pq (thin_pqp hy) (pb.fst ..)
        (by rw [ed]; exact (S.shore_finite v.safe hw).pb_snd _)
      refine ⟨d, ed, pd.bproper pq.charted hy.charted, fun y => ?_⟩
      have eq : (S.rawDegree l).mass f y = 1 / R.Haar.real b.stabilizer ↔
          ECy.push d z = N • ECy.cap β m y := by
        refine ⟨fun p => ?_, fun p =>
          (TabletLaw.every hx hi b x e w ew hw v h y).mp ⟨d, ed, z, hz, p⟩⟩
        have ey : y = c := (one_unit S b hx hi x e).unique p u
        subst y
        exact hz'
      rw [eq, ← (ECy.eval_id_injective (thin_pqp hy)).eq_iff]
      have deg : β.HasDegree (S.overhead l - m) :=
        (S.forgetOp_degree h).base r
      rw [ECy.eval_push pd (thin_pqp hy).chart IsPullback.of_id_fst, hz, map_smul,
        ECy.eval_cap hx.charted hy.charted (s.base r).rep hy.dim deg
          (thin_pqp hx).chart IsPullback.of_id_fst]
      rfl
    · have := Badge.dots_finite v.safe hw v.fits b
      change 0 < Nat.card (Badge.Dots ..)
      exact Nat.card_pos_iff.mpr ⟨⟨b.stamper _ v.fits () ew,rfl⟩,this⟩
    · intro _ _ _ z hz
      have tc := (TabletLaw.every hx hi b x e w ew hw v h z).mpr hz
      have one := Luster.degree hx e
        (show S.tablet f b z from ⟨inferInstance,w,ew,a,hw,q,v,h,tc⟩)
      let p0 := b.low q.l
      let p := (ptIso _).hom ≫ ofPoint p0 ≫ wing p0
      have mt : PerfectQP (R.meadow (S.Wing q.l)) := MeadowQP.pqp _
      have := mt.good
      have du := (pt_duality R.k).strong (R.meadow_strong (S.Wing q.l))
      have hp : PerfectQP (pt R.k) := PerfectQP.pt R.p
      refine ⟨_, wing p0, p, Op.fromClass ((R.meadowOp _).eval (ptClass _)) p (ptClass _),
        mt, ?_, ?_⟩
      · intro y g
        have ey : (pb.fst _ _).app y = p0 := g
        have iso := glint hy y
        rw [ey] at iso
        apply measureSpot (thin_pqp hy) mt hp y _ p _ iso _ du
        · have low : (S.forget h).app p0 = f.app x := (b.forget_low h).trans e
          have sx : (pb.snd _ _).app y = x := by
            have := hx.closed.mono
            apply app_injective f
            rw [← comp_app, ← r.w, comp_app, ey, low]
          rw [Op.base_eval]
          refine (S.wing_degree_raise h p0 r.flip _ iso _).trans ?_
          rw [low, Category.assoc, ofPoint_comp,sx]
          exact one
        · simp
        · simp [p,← ey, ofPoint_comp]
      · intro d g
        have ep : (pb.snd _ _).app d = p0 := g
        obtain ⟨i,ei,_⟩ := tc
        have ey : (pb.fst _ _).app (i.app d) = p0 := by rw [← comp_app, ei, ep]
        have ji : {u | i.app u = i.app d}.Finite := by
          have hg := Badge.dots_finite v.safe hw v.fits b
          have ff : {u | p0 = (pb.snd _ _).app u}.Finite :=
            (show {u | b.low _ = (pb.snd (S.shore q.t q.m w) (S.run v.fits)).app u}.Finite
              from Set.finite_coe_iff.mp hg)
          exact ff.subset fun u e =>
            by change p0 = _
               rw [← ei, comp_app, show i.app u = i.app d from e, ey]
        have iso := glint hy (i.app d)
        rw [ey, ← ofPoint_comp, ← Category.assoc] at iso
        have id := (isolated_counts pq (thin_pqp hy) i d ji).comp iso
        rw [← Category.assoc, ei] at id
        apply measureSpot pq mt hp d _ p _ id _ du
        · rw [show p0 = d.val.2 from g.symm]
          exact stamp_degree v.safe hw v.fits d
        · simp; rfl
        · simp [p,← ep, ofPoint_comp]

theorem protractor [S.DuneLaw] [GrassChowAPI R.k] :
    S.Protractor where
  convention := indication S
  positive := positive_volume S
  check := azimuth S
  aux j := by
    intro P
    have sm := grass_smooth (QC.free_fin_hasRank (pt R.k) ((S.profile j.1).dim j.2 + 1)) 1
    have pl : BProper P.toPt :=
      grass_proper (QC.free_fin_hasRank _ _).isBundle 1
    have : Good P := pl.rep (.id_horiz _)
    have := ChowModelAPI.zariski P
    exact ⟨ChowModelAPI.proj_equiv R.p _,_,sm.flat⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
