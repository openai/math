module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.API
import OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.Annual
import OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.Transfer
import OAI.NumberTheory.Langlands.LatticeModifications.Ends

/-!
# Prove the raw insertions work

Reduce every spectator identity to the corresponding annual identity.
For the mark's columns and rows, lift with support so they can be inserted
in the annual entries. See Annual and Transfer.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw
open _root_.CategoryTheory Filter PIT Supply Enlarge
open scoped Ac

namespace Case

variable [Serre.Available.{0}] (c : Case)

abbrev batch := c.P.bill.stamp.batch
abbrev Packet := c.frame.book.Packet
abbrev box (p : c.Packet) := p.val.box
abbrev atom (x : c.J.Obj) := (c.grain x).atom
abbrev contract := c.f.t.contract
abbrev V (i) := (c.E i).V

variable {a b : c.thread} {x y : c.J.Obj} {p q : c.Packet}

abbrev matrix (f : p ⟶ q) (i) :=
  (c.frame.book.rep f).val i (c.P.v.mask i)

abbrev edge (e : c.J.edge x y) (p : c.Packet) (i) :=
  Annual.edge (c.batch i) (c.box p i) (c.shot e i)

abbrev ray (x) (f : p ⟶ q) (i) :=
  Rollout.ray c.P.M i (c.batch i) (c.atom x i) (c.matrix f i)

abbrev rayUp (x) (f : p ⟶ q) (i) := (c.boosts i).map (c.ray x f i)

/-! ### Moving to annual arrows -/

lemma bigger (x : c.J.Obj) (p) (h : c.live x p) :
    c.easel.larger.plan.ok (c.easel.larger.obj x.val p) :=
  c.easel.ok_via _ (c.ok x p h)

lemma agg_edge (e : c.J.edge x y) (p h k) :
    Aggregates c.R (c.rig.edge e p h k) (c.edge e p) :=
  ((c.rig.rim x p h).hom_seq_eq_iff.mp (c.easel.larger.plan.totalMap_hom _ _
    (c.bigger x p h) (c.bigger y p k) (c.edge e p)).symm).symm

lemma agg_ray (x) (f : p ⟶ q) (h k) :
    Aggregates c.R (c.rig.ray x f h k) (c.rayUp x f) :=
  ((c.rig.rim x p h).hom_seq_eq_iff.mp (c.easel.larger.plan.totalMap_hom _ _
    (c.bigger x p h) (c.bigger x q k) (c.rayUp x f)).symm).symm

lemma agg_step (x a p h) :
    Aggregates c.R (c.R.stock.F.map (c.step x a p h).hom)
      (fun i => (c.V i).F.map (c.annualStep x a p i).hom) :=
  Aggregates.passive c.R _ _ (c.step_hom ..)

lemma agg_passive (f : Mor a b) :
    Aggregates c.R (c.R.stock.F.map (c.via.map f)) (c.static f) :=
  (c.aggregate_static f).symm

lemma agg (f : c.Insertion a b) :
    Aggregates c.R (c.aggregate f) f :=
  rfl

/-- For each ray, almost everywhere the entries are supported outside the
old seed region, which is a bank. -/
lemma held (v : c.P.Valid) (f : p ⟶ q) :
    ∀ᶠ i in c.U.f, c.f.T.Bank c.f.regionSeed ∧
      Disjoint c.f.regionSeed c.f.regionTest ∧
      Rollout.Held c.P.M i c.f.regionTest (c.matrix f i) := by
  obtain ⟨_, _, _, h⟩ := v
  filter_upwards [c.sound.uses f, h.scenery.regionSeed, h.scenery.region_disjoint]
    with i hf hb hd
  exact ⟨hb, hd, fun _ _ => hf _ _ _⟩

lemma spare [Rollout.Tools] (v : c.P.Valid) (x) (f : p ⟶ q) (h k) :
    c.R.stock.stored.Supports c.bankᶜ (c.rig.ray x f h k) := by
  refine (c.agg_ray x f h k).supports (fun i => (c.site i)ᶜ) ?_
  filter_upwards [c.held v f, c.marked] with i hr hm
  have hist := (Rollout.Tools.facts c.P.M i (c.batch i)).ray_support
    (c.atom x i) (c.matrix f i) hr.2.2
  exact (c.E i).supports_compl hm hr.2.1 hist

/-- A tiny support of the entry suffices for all readings, uniformly. -/
lemma thin (e : c.J.edge x y) :
    ∃ t, c.store.Tiny t ∧ ∀ p h k, c.R.stock.stored.Supports t (c.rig.edge e p h k) := by
  choose t ht hs using fun i => (c.pull i).stored.exists_tiny (c.shot e i).arr
  refine ⟨c.U.cls t, (c.U.store_tiny _ t).mpr (.of_forall ht), fun p h k =>
    (c.agg_edge e p h k).supports t (.of_forall fun i => (c.pull_supports ..).mp ?_)⟩
  exact Annual.supports_edge _ _ _ (hs i)

/-! ### Steps and marks -/

def mark [Rollout.Tools] (v : c.P.Valid) (hb : c.store.Bank c.bank) (x a) :
    c.rig.Mark x (c.via a) (c.attach x a) where
  live p := (c.live_attach x a p).symm
  step p h _ := c.step x a p h
  ray_step {p q} f h _ k _ := by
    refine (((c.agg_ray x f h k).wr (c.via a)).seq (c.agg_step ..)).eq
      ((c.agg_step ..).seq (c.agg_ray (c.attach x a) f h k)) ?_
    exact (c.held v f).mono fun i hi => Pull.wr (c.V i) c.contract
      (c.rollStep x a p i).hom (c.rollStep x a q i).hom
      (Annual.step_ray c.P.M i (c.batch i) (c.box p i) (c.boosts i) (c.matrix f i)
        (a.val i) (c.atom x i) hi.1 (fun _ _ => (hi.2.2 _ _).mono hi.2.1.le_compl_left))
  column f hf := by
    obtain ⟨g, hg, hs⟩ := Aggregates.lift c.R (t := c.site) hb f hf
    let u (i) := Pull.col (c.V i) c.contract (a := a.val i) (g i)
    let e := c.make x (c.attach x a) le_rfl
      (fun i => Column.into _ (u i) _ _)
      (.of_forall fun i => Annual.supports_into _ _ _ (Pull.supports_col _ _ (hs i)))
    refine ⟨e, fun p h _ => (c.R.stock.F.iso (tRUnit (c.wire x p h))).hom_seq_eq_iff.mp ?_⟩
    refine ((Aggregates.runit c.R _).seq (c.agg_edge e p h h)).eq
      ((hg.wl _).seq (c.agg_step ..)) ?_
    exact .of_forall fun i => (Pull.wl_col (c.V i) c.contract (c.rollStep x a p i).hom
      (f := g i) (Annual.step_in c.P.M i (c.batch i) (c.box p i) (c.boosts i) (c.atom x i)
        (u i))).symm
  row f hf := by
    obtain ⟨g, hg, hs⟩ := Aggregates.lift c.R (t := c.site) hb f hf
    let u (i) := Pull.row (c.V i) c.contract (a := a.val i) (g i)
    let e := c.make (c.attach x a) x le_rfl
      (fun i => Annual.exit _ _ _ (u i))
      (.of_forall fun i => Annual.supports_exit _ _ _ (Pull.supports_row _ _ (hs i)))
    refine ⟨e, fun p _ h => (c.R.stock.F.iso (c.step x a p h)).hom_seq_eq_iff.mp ?_⟩
    refine ((c.agg_step ..).seq (c.agg_edge e p h h)).eq
      ((hg.wl _).seq (Aggregates.runit c.R _)) ?_
    exact .of_forall fun i => (Pull.wl_row (c.V i) c.contract (c.rollStep x a p i).hom
      (f := g i) (Annual.step_out c.P.M i (c.batch i) (c.box p i) (c.boosts i) (c.atom x i)
        (u i))).symm

lemma good [Rollout.Tools] (v : c.P.Valid) (hb : c.store.Bank c.bank) : c.rig.Good where
  bank := hb
  scale := AF.scales_id _
  spare x _ _ f := c.spare v x f
  thin e := by
    obtain ⟨t, ht, h⟩ := c.thin e
    exact ⟨t, ht, fun _ _ _ => (h ..).mono le_sup_left⟩
  supply x d := by
    obtain ⟨a, ha⟩ := Bench.Thread.width c.U c.P.M.bench (len _ d) ((len _).nonneg d)
    have hv := (c.f.binding c.I).length c.U (fun _ => c.f.scale) a
    exact ⟨_, _, ha.symm.trans hv.symm, ⟨c.mark v hb x a⟩⟩

/-! ### Conclude -/

lemma result [Rollout.Tools] (v : c.P.Valid) (hb : c.store.Bank c.bank) : c.Result where
  good := c.good v hb
  insert x a := ⟨c.mark v hb x a, fun _ _ => rfl⟩
  spectate {x y} e a p h k := by
    refine (((c.agg_edge e p h k).wr (c.via a)).seq (c.agg_step ..)).eq
      ((c.agg_step ..).seq (c.agg_edge (c.plus e a) p h k)) ?_
    exact .of_forall fun i => Pull.wr (c.V i) c.contract
      (c.rollStep x a p i).hom (c.rollStep y a p i).hom
      (Annual.step_edge c.P.M i (c.batch i) (c.box p i) (c.boosts i) (c.pull i).stored
        (c.shot e i) (a.val i))
  insertArrow x {a b} f hf p h := by
    refine (((c.agg f).wl _).seq (c.agg_step ..)).eq
      ((c.agg_step ..).seq (c.agg_edge (c.enter x f hf) p h h)) ?_
    exact .of_forall fun i => Pull.wl (c.V i) c.contract
      (c.rollStep x a p i).hom (c.rollStep x b p i).hom
      (Annual.step_insertEntry c.P.M i (c.batch i) (c.box p i) (c.boosts i)
        (c.atom x i) (a := a.val i) (b := b.val i) (f i))
  last x p h := by
    refine Pull.last c.R.stock c.via (c.inner x _ p h).hom _ ?_
    refine ((c.agg_passive _).seq (c.agg_edge (c.drop x) p h h)).eq
      (c.agg_passive _) ?_
    exact .of_forall fun i => (Annual.sees_add c.P.M i (c.batch i) (c.box p i) (c.boosts i)
      (c.atom x i).g ((c.pull i).F.map (tRUnit (c.aux x i)).hom)).last
  join x a b p h := by
    refine Pull.join c.R.stock c.via (c.inner x a p h).hom
      (c.inner (c.attach x a) b p h).hom (c.inner x (a ⊗ₒ b) p h).hom _ ?_
    refine ((c.agg_passive _).seq ((c.agg_passive _).seq
      (c.agg_edge (c.combine x a b) p h h))).eq
      ((c.agg_passive _).seq (c.agg_passive _)) ?_
    exact .of_forall fun i => (Annual.sees_add c.P.M i (c.batch i) (c.box p i) (c.boosts i)
      (c.atom x i).g ((c.pull i).F.map (tAssoc (c.aux x i) (a.val i) (b.val i)).hom)).joinEnd

end Case

public theorem of_tools [Rollout.Tools] : API :=
  ⟨fun c => c.result⟩

end OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw
