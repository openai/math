module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Ride.Stateroom
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Contraction from a calibrated pair of orientations -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen

open Langlands
open _root_.CategoryTheory Langlands.AG Space Wall Lintel Sea

variable {k : Type} [Field k] {X Y Z T : Space k}

lemma both_onSet {g : X ⟶ Y} {U} (op : IsOpen U) (iso : IsoAbove g U) :
    Both g U (X.onSet (ptMap g ⁻¹' U)).ι := by
  let a := (Y.onSet U).preimageMap g
  have : IsIso a := IsoAbove.iff_isIso.mp iso
  refine ⟨iso, (OpenImm.of_isIso a).comp (openImm_onSet op), ?_⟩
  change Set.range (ptMap (a ≫ (Y.onSet U).ι)) = _
  have e : Set.range (ptMap a) = Set.univ := (ptHomeo (asIso a)).surjective.range_eq
  rw [ptMap_comp', Set.range_comp, e,
    Set.image_univ, range_ptMap_onSet]

section
variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] [Good (pt k)]
  [ChartDimAPI k] [ECyAPI k] [FlatBasic k] [Slick k] [ChowPointAPI k]

/-- Suppose we have a common space Z that is open in X, proper over Y,
an isomorphism on dense opens with matched orientations.
After product with a test T, the cycle on T×X restricts then pushes to the
cycle on T×Y; the second step is a Cabin. -/
lemma crossing
    {U} {g : Z ⟶ Y} (pr : PQPProper g)
    {B} {h : B ⟶ Z} (w : Both g U h)
    {i : Z ⟶ X} (op : OpenImm i)
    {d : ℕ} (px : PerfectQP X) (dx : DimLE X d)
    (dense : Dense (Set.range (ptMap (h ≫ i))))
    (dy : Lintel.Draft Y d U)
    {x : AbsOp X} {y : AbsOp Y}
    (orient : x.chain (flatOp (h ≫ i)) = y.chain (flatOp (h ≫ g)))
    (gx : x.HasDegree (-(d:ℤ))) (gy : y.HasDegree (-(d:ℤ)))
    {V} {m : ℕ} (dt : Lintel.Draft T m V)
    {t : AbsOp T} (gt : t.HasDegree (-(m:ℤ))) :
    Cabin (ptMap prod.fst ⁻¹' V ∩ ptMap prod.snd ⁻¹' U) (m+d)
      (sea (crate t y)) (prod.map (𝟙 T) g)
      (etPull (prod.map (𝟙 T) i) (sea (crate t x))) := by
  have pz := px.openImm op
  have b := dt.pair dy
  have dz : Lintel.Draft Z d (ptMap g ⁻¹' U) := by
    refine ⟨pz, pz.charted.dimLE_etale px.charted op.etale dx,
      dy.op.preimage (continuous_ptMap _), fun z e => ?_⟩
    have t := (pz.charted.hasDim_etale px.charted op.etale z).mpr e
    obtain ⟨v, hv⟩ := (pz.openImm w.left).charted.hits_dense px.charted dense dx t
    rw [ptMap_comp] at hv
    exact w.range_left.le ⟨v, op.pt.injective hv⟩
  have w' := w.base (prod.map_snd_pb T g) (prod.map_snd_pb T h)
  have a := dt.pair dz
  have pr' := pr.base (prod.map_snd_pb T g)
  have ei := op.etale.base (prod.map_snd_pb T i)
  have gx' := etPull_grade (dt.pqp.prod px) a.pqp ei (depth _ _ gt gx)
  refine ⟨b, ?_, pr', w'.iso.mono Set.inter_subset_right, gx', ?_⟩
  · rw [Set.preimage_inter, ← Set.preimage_comp, ← Set.preimage_comp,
      ← ptMap_comp', ← ptMap_comp']
    rw [← Set.preimage_comp (g := ptMap g), ← ptMap_comp'] at a
    exact a
  · refine w'.push_eq a.pqp b.pqp (pr'.bproper_of_target b.pqp) b.dim
      (fun z e => (b.hit z e).2) gx' (depth _ _ gt gy) ?_
    rw [← etPull_comp (a.pqp.openImm w'.left) a.pqp (dt.pqp.prod px) w'.left.etale ei]
    have := px.good
    have := dy.pqp.good
    have := dt.pqp.good
    exact (right _ _ (w.left.comp op).bsmooth.flat).symm.trans
      ((congrArg (fun z => sea (crate t z)) orient).trans
        (right _ _ w.right.bsmooth.flat))

end

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChartChow R.k] [Good (pt R.k)] {S : Shape R}

@[expose] def tide (S : Shape R) : CH (Bay S) :=
  sea (crate (R.stream _) (R.meadowOp _))

variable {U : Set (R.meadow S.Rung).Pt}
section
omit [ChartChow R.k] [Good (pt R.k)]
variable [ChartDimAPI R.k] [MeadowQP R.toGround] [R.Basis]
  [QPFlatAPI R.k] [FlatAPI R.k]

lemma draft_meadow (op : IsOpen U) (dense : Dense U) :
    Lintel.Draft (R.meadow S.Rung) S.dim U :=
  .full (MeadowQP.pqp _) (S.card_rung ▸ Water.meadow_dim R _) op dense

lemma draft_bay (op : IsOpen U) (dense : Dense U) :
    Lintel.Draft (Bay S) (S.dim + S.dim + 1) (reach U) := by
  have r : Lintel.Draft (River S) (↑(S.dim+1)) (ptMap prod.fst ⁻¹' R.generic) := by
    push_cast
    rw [← S.card_rung]
    exact ⟨streamQP _, Water.river_dim R _,
      (generic_open _).preimage (continuous_ptMap _), Water.river_gen R _⟩
  rw [reach, bell, ptMap_comp', Set.preimage_comp, add_right_comm,
    ← Nat.cast_add_one]
  exact r.pair (draft_meadow op dense)
end

namespace Ride
variable {O : Layer S} [NeZero O.level] {X : Farm O}
    {b : Badge S (baseAlg R.k)} {f : Fan S}
    {c : Fork O b} {W : X.Skiff f.yachtLoad} {y : O.space (baseAlg R.k)}
    (r : Ride c W y) (j : f.Jib)

@[expose] def aim := prod.map r.p.aim (𝟙 (R.meadow S.Rung))
@[expose] def openY := prod.map (𝟙 r.p.T) f.yachtOpen.ι
@[expose] def runY := prod.map (𝟙 r.p.T) j.delta

lemma openY_imm : OpenImm r.openY :=
  (openImm_onSet (f.yachtU.isClosed_zeroSet f.yachtLine.isLine.isBundle).isOpen_compl).base
    (prod.map_snd_pb ..)

lemma reached : ptMap r.aim ⁻¹' reach U =
    ptMap prod.fst ⁻¹' r.p.pass ∩ ptMap prod.snd ⁻¹' U := by
  have e : r.aim ≫ bell = prod.fst ≫ r.p.base ≫ O.t := by
    change prod.fst ≫ r.p.cut ≫ (r.p.localize ≫ c.comb.inc) ≫ prod.fst = _
    rw [r.pocket.localizes]; rfl
  simp only [reach, Pocket.pass, Layer.generic, Set.preimage_inter, ← Set.preimage_comp,
    ← ptMap_comp', e]
  rfl

lemma aim_chart [ChartDimAPI R.k] [MeadowQP R.toGround] : PQPChart r.aim :=
  ⟨r.pocket.tChart.domain.prod (MeadowQP.pqp _),
    r.pocket.tChart.etale.base (prod.map_fst_pb ..)⟩

lemma aim_origin :
    IsPullback (prod.lift (here r.p.site) (earth _ _)) (𝟙 _) r.aim (buoy S) :=
  .of_right r.pocket.unique.flip (prod.hom_ext r.pocket.unique.flip.w rfl)
    (prod.map_fst_pb ..)

variable [ChartDimAPI R.k] [MeadowQP R.toGround] [R.Basis]
  [ECyAPI R.k] [QPFlatAPI R.k] [FlatAPI R.k] [Slick R.k]
variable [BrookeAPI R] [RunAPI S] [ChowPointAPI R.k]

lemma cabin_reach (pr : PQPProper j.delta) (hj : j.Regular f.yachtOp U)
    {Z} {u : Z ⟶ r.B.P} {v} (s : IsPullback u v r.keel r.openY) :
    Cabin (ptMap r.aim ⁻¹' reach U) (S.dim + S.dim + 1)
      (etPull r.aim (tide S)) (v ≫ r.runY j) (etPull u r.z) := by
  have h := r.cabin.extend s
    ⟨r.cabin.base.pqp.openImm r.openY_imm, r.openY_imm.etale⟩
  rw [r.reached]
  refine h.trans ?_ ?_
  · have op : OpenImm f.yachtOpen.ι :=
      openImm_onSet (f.yachtU.isClosed_zeroSet f.yachtLine.isLine.isBundle).isOpen_compl
    have t : Lintel.Draft r.p.T (↑(S.dim+1)) r.p.pass := by
      push_cast
      exact ⟨r.pocket.tChart.domain, r.pocket.dim,
        ((generic_open _).preimage (continuous_ptMap _)).preimage (continuous_ptMap _),
        r.pocket.hit⟩
    have a := streamQP (R := R) S.Rung
    have := a.good
    have d := draft_meadow hj.op hj.dense
    have := d.pqp.good
    rw [tide, aim, ← left _ _ (Slick.et_bsmooth t.pqp a r.pocket.tChart.etale).flat,
      show (f.yachtLoad.dim : ℤ) = S.dim from rfl, add_right_comm, ← Nat.cast_add_one]
    have y := r.valid.payload
    exact crossing (d := S.dim) pr (both_onSet hj.op hj.iso) op y.pqp y.dim hj.dense_above d
      hj.orientation y.degree (S.card_rung ▸ (R.meadow_strong _).degree)
      t (by push_cast; exact r.pocket.source_strong.degree)
  · simp only [Set.preimage_inter, ← Set.preimage_comp, ← ptMap_comp']
    exact Set.inter_subset_left

end Ride

attribute [local instance_reducible] Roster.duo

variable {O : Layer S} [NeZero O.level] {b : Badge S (baseAlg R.k)}

@[expose] def Upright (c : Fork O b) : Prop :=
  ∀ {A} (x : c.comb.X A), c.comb.W.app x = (earth _ _).app () →
    c.comb.base.app x = (Shape.riser (b.low _)).app (c.comb.z.app x)

variable {P : Layer S.duo} {f : Fan S} {X : Farm O} {X' : Farm P}
  {c : Fork O b} {W : X.Skiff f.yachtLoad} {y : O.space (baseAlg R.k)}
  {j : f.Jib} {π' : X'.space ⟶ P.space} {p' : P.space.Pt}
  {u : Fire X} {u' : Fire X'} {x : EPicR X.special.gd} {x' : EPicR X'.special.gd}
  (h : Stitch j W.base π' W.view b (bpt (here y)) p' u u' x x')

variable [ChartDimAPI R.k] [MeadowQP R.toGround] [R.Basis]
  [ECyAPI R.k] [QPFlatAPI R.k] [FlatAPI R.k] [Slick R.k]
  [BrookeAPI R] [RunAPI S] [ChowPointAPI R.k]
  [ChernAPI R.k] [CycleAPI R.k] [TotalChowAPI R.k]
  [CarrierAPI R.k] [TouchAPI R.k]

lemma central (pr : PQPProper j.delta) (hj : j.Regular f.yachtOp U)
    (up : Upright c) (hw : W.Valid) {q} (dr : Draft c W u x y q) :
    ∃ l : Curve S X.space f,
      Stitch.Central j W.base W.view b (bpt (here y)) l ∧
      Seated (S.dim+S.dim) (reach U) (tide S) (buoy S) h.coefficient l.a
        (u.mark.pull l.g) (h.wage l.g l.k) q := by
  obtain ⟨r, e⟩ := Ride.exists_bearing hw dr h.bill
  have s := pb.isPullback r.keel r.openY
  let i := pb.fst r.keel r.openY
  let a := (pb.snd r.keel r.openY ≫ r.runY j) ≫ r.aim
  let k := pb.snd r.keel r.openY ≫ prod.snd
  let g := i ≫ r.B.table
  have w : i ≫ r.B.aim = a ≫ prod.fst :=
    congrArg (· ≫ prod.fst ≫ r.p.aim) s.w
  have v : g ≫ W.view = k ≫ f.yachtOpen.ι :=
    congrArg (· ≫ prod.snd) s.w

  have safe (z) (hz : z ∈ u.mark.zeros) :
      ptMap W.view z ∉ f.yachtU.zeroSet ∧
      ∀ n, ptMap W.view z ∈ (j.V n).zeroSet := by
    obtain ⟨_, rfl, t⟩ := u.there hw.fertile hz
    exact h.safe _ t
  have inc : (u.mark.pull r.B.table).zeros ⊆ Set.range (ptMap i) := by
    rw [Mark.pull_zeros, s.range_ptMap, Ride.openY, (prod.map_snd_pb ..).flip.range_ptMap]
    intro z hz
    rw [Set.mem_preimage, Set.mem_preimage, ← ptMap_comp]
    apply (range_ptMap_onSet _).ge
    change ptMap (r.B.table ≫ W.view) z ∉ _
    rw [ptMap_comp]
    exact (safe _ hz).1
  have oi := r.openY_imm.base s.flip
  refine ⟨⟨⟨_, a, g⟩, k⟩, ⟨?_, v, rfl, ?_, ?_⟩, ?_, _, _, _, 
    pb.snd _ _ ≫ r.runY j, etPull i r.z, r.aim_chart, r.aim_origin, rfl,
    ?_, ?_⟩
  · change (a ≫ prod.fst) ≫ prod.fst = (i ≫ r.B.table) ≫ _
    rw [← w, Category.assoc, r.time]; rfl
  · intro z hz
    change ptMap _ (ptMap (i ≫ _) z) = _
    rw [ptMap_comp]
    apply r.through
    rw [← ptMap_comp, w, ptMap_comp, show ptMap a z = _ from hz, ← bpt_comp]
    rfl
  · intro A z
    have eq := up (r.cursor.app (i.app z)) (by rw [← Space.comp_app, r.wing]; rfl)
    rw [← Space.comp_app, r.raw, ← Space.comp_app _ c.comb.z, r.position,
      ← Space.comp_app i (_ ≫ prod.snd), ← Category.assoc i _ prod.snd, w] at eq
    exact eq
  · change (u.mark.pull g).zeros ⊆ ptMap a ⁻¹' _
    rw [Mark.pull_zeros, range_bpt]
    intro z hz
    have c₁ : ptMap prod.fst (ptMap a z) = bpt (spring S) := by
      rw [← ptMap_comp, ← w, ptMap_comp]
      exact e.stay (by rw [← ptMap_comp]; exact hz)
    have c₂ : ptMap prod.snd (ptMap a z) = bpt (earth _ _) := by
      rw [← ptMap_comp, show a ≫ prod.snd = k ≫ _ from rfl, ptMap_comp]
      apply stop
      rw [← ptMap_comp, ← v, ptMap_comp]
      exact (safe _ hz).2
    rw [Set.mem_preimage, ← split_pt _ _ c₁, c₂, ← bpt_comp]
    exact rfl
  · rw [Nat.cast_add]
    exact r.cabin_reach j pr hj s
  · change Charge _ _ (_ • issue (h.wage g k).L) _ _
    rw [← h.price g k v, ← map_smul, send_comp i r.B.table]
    refine e.charge.lift r.qp (r.qp.openImm oi) (.inr ⟨oi.etale, ?_, rfl⟩)
    intro F l t
    have s := pb.isPullback l i
    refine (oi.base s.flip).isIso (fun z => ?_)
    change z ∈ Set.range _
    rw [s.range_ptMap]
    exact inc (t.range.le ⟨_, rfl⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
