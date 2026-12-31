module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Dock
public import OAI.NumberTheory.Langlands.AG.Op.Notch

/-! Focusing the supported sweep on a single sector. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG Space uBranch Railway

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {a t l : ℕ} {w : List (Step n E)}
  (c : Mosaic w)
  (r : MarkRange w a t l) (z : Postmark p k n σ a)

variable (p k σ a)

abbrev dock : c.harbor p k σ a ⟶ c.tile p k := pb.fst ..

abbrev checkin : c.harbor p k σ a ⟶ pegs p k n σ a := pb.snd ..

abbrev finger : pegs p k n σ a ⟶ latSpace p k n E :=
  bounded.last .. ≫ (ball ..).ι

omit [Finite E] in
lemma checkin_pb :
    IsPullback (c.dock p k σ a) (c.checkin ..) (c.tileBase ..) (finger ..) := by
  have e : finger (n := n) p k σ a = bounded.path .. ≫ chain.src .. :=
    show bounded.path p k σ ([] : List (Step n E)) a ≫ chain.tgt .. = _ from by rw [chain.tgt_nil]
  rw [e]
  exact (pb.isPullback ..).paste_horiz (c.aft_pb ..)

variable {p k σ a}

def berth : c.loomPatch z ⟶ c.harbor p k σ a :=
  (c.checkin_pb ..).lift (pb.fst ..) (pb.snd .. ≫ z.peg) (pb.condition ..)

omit [Finite E] in
@[reassoc] lemma berth_dock : c.berth z ≫ c.dock .. = pb.fst .. :=
  (c.checkin_pb ..).lift_fst ..

omit [Finite E] in
lemma berth_pb :
    IsPullback (c.berth z) (pb.snd ..) (c.checkin ..) z.peg :=
  .of_right (by rw [berth_dock]; exact pb.isPullback ..)
    ((c.checkin_pb ..).lift_snd ..) (c.checkin_pb ..)

lemma sector_read :
    ∃ j, IsPullback (c.select r z) j ((c.dinghy p k σ r).read) (c.berth z) := by
  have e : (c.dinghy p k σ r).read ≫ c.checkin .. = c.peek p k σ r :=
    (c.dinghy p k σ r).read_cart.w
  have h := c.berth_pb z
  refine ⟨h.lift (c.select r z ≫ (c.dinghy p k σ r).read) (toPt _)
    (by rw [Category.assoc,e]; exact (c.sector_pb ..).w.symm),
    .of_bot ?_ (h.lift_fst ..).symm h⟩
  rw [h.lift_snd,e]
  exact (c.sector_pb ..).flip


variable [ChowBM k] [Biv (Space k)] [TileOrientation p k n E] [ChainOrientation p k n E]

variable (p k) in
def mast : Op (c.aft p k) :=
  (c.tileOrient ..).base (c.aft_pb ..)

variable [TileOrientationLaws p k n E]

omit [Finite E] [ChainOrientation p k n E] in
lemma mast_strong : (c.mast p k).Strong (-c.dim : ℤ) :=
  (c.tileOrient_strong ..).base _

variable [ChainOrientationLaws p k n E]

lemma mast_emit :
    (c.dinghy p k σ r).emit (c.mast ..) = (c.yacht p k σ r).emit (c.weft ..) := by
  refine Eq.trans ?_ (c.orient_weft p k).symm
  have e := Op.interchange (c.tileOrient p k) (chain.orient ..)
    (c.tileBase_proper ..).rep (chain.orient_strong ..).rep
    (c.aft_pb ..) (Category.id_comp _) (c.aft_src ..)
  refine e.trans ?_
  rw [chain.orient_nil,(BEquiv.iso _).op_base (c.aft_pb ..).flip]
  exact Op.thenAs_unit _ (c.tileBase_proper ..).rep

variable (p k) in
def sail (u : A (c.tile p k)) : Op (c.aft p k) :=
  (c.mast p k).thenAs u (Category.id_comp _)


omit [ChainOrientationLaws p k n E] [ChainOrientation p k n E] in
lemma sail_run (u : A (c.tile p k)) :
    (c.dinghy p k σ r).run (c.sail p k u) =
      ((c.dinghy p k σ r).run (c.mast p k)).thenAs
        (A.pull (c.iris ..) u) (Category.id_comp _) :=
  Op.thenAs_base (c.mast ..) u (c.mast_strong.rep) (.id _) _ (.id_vert _) _ _

variable (p k σ a) in
omit [Finite E] [ChowBM k] [Biv (Space k)] [TileOrientation p k n E]
  [TileOrientationLaws p k n E] [ChainOrientationLaws p k n E] [ChainOrientation p k n E] in
lemma pier_pb :
    IsPullback (c.dock ..) (c.pier p k σ a) (c.tileChain ..) (bounded.path ..) :=
  cross_cart _ _

def cargo (x : Op (bounded p k σ w a).toPt) : Op (c.harbor p k σ a).toPt :=
  x.thenAs ((c.weft ..).base (c.pier_pb ..)) rfl


variable [MarkProper p k n E]

omit [Finite E] [ChainOrientationLaws p k n E] [ChainOrientation p k n E] in
lemma harbor_proper : BProper (c.harbor p k σ a).toPt :=
  ((c.tileBase_proper ..).base (c.checkin_pb ..)).comp bounded.proper

variable [Orientation k] [PostmarkAPI p k n E] [Pristine p k n E] [MarkerAPI p k n E]
  [JetOrientation p k n E] [JetOrientationLaws p k n E]
  [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]
  [FlatBasic k] [AffineEtaleAPI k] [ChowModelAPI k] [PristinePD p k n E]
  [JetHomotopy p k n E] [JetAcyclic p k n E] [LoftLaw p k n E]

lemma displayed (x : Op (bounded p k σ w a).toPt) (u : A (c.tile p k))
    (e : (c.cargo x).notch (c.berth z) rfl =
      (z.atom.thenAs ((c.dinghy p k σ r).mark (c.sail p k u)) rfl).notch (c.berth z) rfl) :
    ((bounded.pd t l x).base (c.views_pb ..)).thenAs (flatOp (c.select r z)) rfl =
      (A.pull (c.iris p k σ l) u).thenAs (flatOp (c.look r z)) rfl := by
  let R := c.dinghy p k σ r
  obtain ⟨j,s⟩ := c.sector_read r z
  have he : (R.ticket (x.thenAs ((c.yacht p k σ r).mark (c.weft ..)) rfl)).notch (c.select r z) rfl =
      (R.ticket _).notch (c.select r z) rfl :=
    Op.poincare_notch (returnLeg.strong_orient ..) R.calibrated c.harbor_proper.rep s
      ((PostmarkAPI.open_peg z).bsmooth.flat.base (c.berth_pb z).flip) _ _ e
  have hr := c.mast_strong (p := p) (k := k) |>.rep
  have hy := (c.tileChain_proper p k).rep
  have self : R.Linked R := ⟨rfl,rfl,rfl⟩
  have see := c.flat_see (p := p) (k := k) (σ := σ) r
  have sel := (c.open_select r z).bsmooth.flat
  have : Mono (c.select r z) := (c.open_select ..).mono
  erw [(c.yoke p k σ r).sweep hr hy (c.mast_emit _),
       self.sweep hr hr rfl,
       Op.thenAs_notch _ _ (hr.base R.cartA) see.rep sel _ _ rfl rfl,
       Op.thenAs_notch _ _ (hr.base R.cartA) see.rep sel _ _ rfl rfl,
       c.atom_base r z, Op.post_notch_self _ see.rep (c.closed_select ..).bproper sel rfl,
       c.sail_run r u, Op.assoc _ _ _ (hr.base R.cartA) (.id _) (sel.rep.comp see.rep) _ _
         (Category.comp_id _) rfl] at he
  exact (c.mast_strong.base R.cartA).cancel (sel.rep.comp see.rep) rfl he

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
