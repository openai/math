module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pose
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.GD.Discrete
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.NormalLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.TileClosed
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Reading a pose in the glare

When a pose passes through a polarizer, on any test lit on its aim,
one can use the excess identity to read off the petal of a creation,
with full support.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG Space _root_.CategoryTheory Set

section

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [BMLaws (Space k)] [CycleAPI k]
variable {X Y Z A B : Space k}

/-- Pulling back an operation which came as follows: base change an op,
then relax support. -/
private lemma pull_relax
    {i : A ⟶ Z} (hi : BProper i) (x : Op i)
    {g : X ⟶ Z} {s : Set X.Pt} (cs : IsClosed s)
    (j : pb i g ⟶ locus s) (e : j ≫ locus.incl s = pb.snd _ _)
    {f : Y ⟶ X} {t} (ct : IsClosed t) (h : ptMap f ⁻¹' s ⊆ t)
    {a : B ⟶ A} {b : B ⟶ Y} {g' : Y ⟶ Z}
    (fg : f ≫ g = g') (sq : IsPullback a b i g')
    {j' : B ⟶ locus t} (e' : j' ≫ locus.incl t = b) :
    SupOp.enlarge h (SupOp.pull f rfl ((x.base (pb.isPullback i g)).post j e)) =
      (x.base sq).post j' e' := by
  subst g'
  let d := EO.change f (show ptMap f ⁻¹' s = _ from rfl)
  let l := pb.lift a (b ≫ f) (by rw [sq.w,Category.assoc])
  have q : IsPullback l b (pb.snd i g) f :=
    .of_right sq rfl (pb.isPullback ..)
  obtain ⟨w,wd,we⟩ := d.exists_lift (l ≫ j) b (by rw [Category.assoc,e,q.w])
  have u : IsPullback l w j _ := .of_bot (by rw [we,e]; exact q) wd.symm d
  have pi := locus.proper cs
  have pp := cs.preimage (continuous_ptMap f)
  have pj : BProper j :=
    .of_comp_mono (g := locus.incl s) (by rw [e]; exact hi.base (pb.isPullback ..))
  have wj : w ≫ locus.sub h = j' := by
    rw [← cancel_mono (locus.incl t),Category.assoc,locus.sub_incl,we,e']
  rw [SupOp.pull_eq _ _ d, Op.post_base _ pj pi.rep d u we q, Op.base_base]
  subst j'
  exact Op.post_post _ (pj.base u) (locus.proper_sub pp h) (locus.proper ct).rep _ _ e'

end

variable {R : Roster} {S : Shape R} (c : S.Center)
variable {X Y : Space R.k} (L : SlotLevel c.profile.word)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

/-- Predicted defect coefficient for a hue image and stamp. -/
abbrev nick {G : GD X} (g : X ⟶ S.uTrim 1) (d : EStamp G) :=
  c.a.defect (c.hues g) (-c1 d.L.val)

variable [ChernAPI R.k]

lemma pull_nick {G : GD X} (g : X ⟶ S.uTrim 1) (d : EStamp G)
    {H : GD Y} {f} (F : H.Map G f) :
    A.pull f (c.nick g d) = c.nick (f ≫ g) (d.pull F) := by
  change (A.pull f).toRingHom _ = _
  rw [nick, Mosaic.map_defect, map_neg,
    show (A.pull f).toRingHom ∘ c.hues g = _ from funext (pull_hues g f),
    show (A.pull f).toRingHom (c1 d.L.val) = _ from (c1_pull _ _).symm]
  rfl

lemma nick_same {G : GD X} (g : X ⟶ S.uTrim 1) {d d' : EStamp G} (h : d.Same d') :
    c.nick g d = c.nick g d' := by
  have : c1 d.L.val = c1 d'.L.val := c1_iso ((EQC.forget _).mapIso h.choose)
  unfold nick; rw [this]

variable {c}
  [FlatAPI R.k] [TotalChowAPI R.k] [EulerOnAPI R.k]
  [CycleAPI R.k] [ChowModelAPI R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]

open SupOp

lemma Polarizer.flash (Z : c.Polarizer) {g : X ⟶ S.uTrim 1}
    {f : X ⟶ Z.W} (fg : f ≫ Z.g = g)
    {a : Y ⟶ c.a.tile R.p R.k} {i : Y ⟶ X}
    (sq : IsPullback a i (c.a.tileChain ..) (g ≫ c.landing))
    {d : EStamp (GD.discrete X)}
    (hd : d.Same (Z.d.pull (GD.fromDiscrete _ f)))
    {s : Set X.Pt} (cs : IsClosed s) (ds : d.supp ⊆ s)
    {j : Y ⟶ locus s} (e : j ≫ locus.incl s = i) :
    ((c.a.weft R.p R.k).base sq).post j e =
      Op.scale (c.nick g d) (traceInk d s) := by
  subst g
  let F := GD.fromDiscrete Z.action.gd f
  have h : ptMap f ⁻¹' Z.d.supp ⊆ s := by
    rw [← Z.d.pull_supp F, ← hd.supp]; exact ds
  let p := pb.isPullback (c.a.tileChain R.p R.k) (Z.g ≫ c.landing)
  let m := locus.lift (t := Z.d.supp)
    (pb.snd (c.a.tileChain R.p R.k) (Z.g ≫ c.landing)) fun x => by
    rw [Z.support, aim, mem_preimage, mem_preimage, ← ptMap_comp,
      ← ptMap_comp, ← p.w, ptMap_comp]; exact mem_range_self _
  have val : ((c.a.weft R.p R.k).base p).post m rfl =
      Op.scale (c.nick Z.g Z.d) (traceInk Z.d Z.d.supp) :=
    Z.excess _ _ p m rfl
  have c' := Z.d.closed_supp.preimage (continuous_ptMap f)
  have d' : d.supp ⊆ ptMap f ⁻¹' Z.d.supp := by rw [hd.supp, Z.d.pull_supp]
  rw [← pull_relax (c.a.tileChainIncidence ..).bproper _ Z.d.closed_supp m rfl cs h rfl sq e,
    val, pull_scale Z.d.closed_supp, c.pull_nick _ _ F, ← c.nick_same _ hd,
    traceInk_pull Z.d.closed_supp Subset.rfl F, ← traceInk_same c' hd,
    ← traceInk_enlarge c' cs d' h]
  exact (Op.scale_post (locus.proper_sub c' h) (locus.proper cs).rep _ _ _).symm

variable {L}
  [AffineEtaleAPI R.k]
  [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]
  [MarkerProper R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E]
  [MarkerAPI R.p R.k R.n R.E] [PostmarkAPI R.p R.k R.n R.E] [Pristine R.p R.k R.n R.E]
  [TrayAPI R.p R.k R.n R.E] [Mosaic.DecorateLaw R.p R.k R.n R.E]

lemma Pose.read_strict (P : Pose c L X)
    (p : MvPolynomial c.profile.Leg ℚ)
    (z : Postmark R.p R.k R.n R.σ L.a)
    (uniq : ∀ z', z' = z)
    (Z : c.Polarizer) {f : X ⟶ Z.W}
    (fg : f ≫ Z.g = P.traffic)
    {d : EStamp (GD.discrete X)}
    (hd : d.Same (Z.d.pull (GD.fromDiscrete _ f)))
    {s} (e : ptMap P.wing ⁻¹' L.cape R.p R.k R.σ Unit = s)
    (ds : d.supp ⊆ s) :
    SupOp.pull P.wing e (EO.op (L.petal R.p R.k R.σ (c.inkScroll z p))) =
      Op.scale (P.color p * c.nick P.traffic d) (traceInk d s) := by
  let cs : IsClosed s := e ▸ (L.closed_cape ..).preimage (continuous_ptMap _)
  let eye := pb.isPullback (c.a.lid R.p R.k R.σ L.l) P.window
  let b := pb.snd (c.a.lid ..) P.window
  have bs x : ptMap b x ∈ s :=
    ds (by
      rw [hd.supp, EStamp.pull_supp, Z.support, aim, mem_preimage, mem_preimage, mem_preimage,
        ← ptMap_comp, ← ptMap_comp, ← Category.assoc f, fg, ← ptMap_comp,
        ← (P.unroll eye).w, ptMap_comp]
      exact mem_range_self _)
  have hit x : ptMap (b ≫ P.wing) x ∈ L.lit c.a z := by
    obtain ⟨z',m⟩ := c.a.chroma_cover L.range (L.wrap ..)
      (x := ptMap (b ≫ P.wing) x) (by
        rw [← ptMap_comp, Category.assoc, ← eye.w, ptMap_comp]; exact mem_range_self _)
      (by rw [ptMap_comp, ← mem_preimage,e]; exact bs x)
    exact uniq z' ▸ m
  let j := locus.lift b bs
  have je : j ≫ locus.incl s = b := rfl
  have hj : BProper j :=
    .of_comp_mono (g := locus.incl _) ((c.a.closedLid ..).bproper.base eye)
  have rep := (locus.proper cs).rep
  rw [SupOp.pull_eq _ _ (EO.change _ e), inkScroll,
    L.petal_cross _ _ _ _ eye hit _ je, stain,
    ← Op.scale_post hj rep, Z.flash fg _ hd cs ds, Op.scale_mul rep]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
