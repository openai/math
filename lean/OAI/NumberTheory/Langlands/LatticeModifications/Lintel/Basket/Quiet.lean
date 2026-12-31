module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket.Entrance
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Isolating through a quiet neighborhood -/

public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket

open Langlands
open Wall Langlands.AG Space Cup GD

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
variable {m : ℤ} {f : M.space ⟶ O.space} {s : Stroke M.gd}

variable [NeZero O.level]
  {x : S.atlas O.level (baseAlg R.k)} {c : Comb x} {y : O.sp (baseAlg R.k)}
  {p : Pocket O c} {B : Booth M p} {H : Shelf M}

/-- A quiet neighborhood relative to some distinguished points of the raw atlas.
Time-zero, distinguished points read the raw wing; and the cut there is trivial. -/
structure Quiet (c : Comb x) (P : Set (S.atlas O.level (baseAlg R.k))) (U : Set c.X.Pt) :
    Prop where
  op : IsOpen U
  site : ratPt c.site ∈ U
  quiet (v : c.X (baseAlg R.k)) : ratPt v ∈ U → c.time.app v = (0 : R.Coord _) →
    c.base.app v ∈ P →
    (Shape.wing x).app (c.base.app v) = c.W.app v ∧
      (c.W.app v = (earth _ _).app () → v = c.site)

variable [ChartDimAPI R.k]

lemma tag (a : Yard O) (h : H.Stock f s m)
    {P U} (q : Quiet c P U)
    (hp : p.Fit (O.spIncl.app y)) (hy : O.spBase.app y = x)
    (hu : Set.range (ptMap p.localize) ⊆ U)
    (once : ∀ v, p.localize.app v = c.site → v = p.cut.app p.site)
    (owned : ∀ z : H.C (baseAlg R.k), O.spBase.app (H.map.app z) ∈ P)
    (land : ratPt y ∈ Set.range (ptMap H.map)) :
    ∃ t : Tag H p, t.Fit y := by
  let l := pb.fst H.showO p.layer
  let r := pb.snd H.showO p.layer
  have sq := pb.isPullback H.showO p.layer
  obtain ⟨z, ez⟩ := h.thin.charted.exists_ratPt_lift a.charted land
  obtain ⟨v, lv, rv⟩ := sq.exists_app z (p.cut.app p.site)
    ((congrArg _ ez).trans hp.at_layer.symm)
  have cl := h.thin.closed.comp a.closed
  have chart := hp.chart.base
    (PQPProper.of_closedImm h.thin.charted a.valid.charted cl).rep sq
  have lands : H.map.app (l.app v) = y := by rw [lv, ez]
  let g := l ≫ H.map ≫ O.spBase
  have gx : g.app v = x := by rw [Space.comp_app, Space.comp_app, lands, hy]
  have raw (w) : (g ≫ Shape.wing x).app w = p.W.app (r.app w) ∧
      (p.W.app (r.app w) = (earth _ _).app () → r.app w = r.app v) := by
    let d := p.localize.app (r.app w)
    let k := H.map.app (l.app w)
    have ar : c.inc.app d = O.forget.app (O.spIncl.app k) := by
      rw [← Space.comp_app, hp.localizes, Space.comp_app, ← sq.w_app]; rfl
    have e : c.base.app d = g.app w := congrArg Prod.snd ar
    have dU : ratPt d ∈ U := by
      rw [← ptMap_ratPt]
      exact hu ⟨_, rfl⟩
    obtain ⟨read, eq⟩ := q.quiet d dU ((congrArg Prod.fst ar).trans k.2)
      (by rw [e]; exact owned _)
    exact ⟨by rw [Space.comp_app, ← e]; exact read, fun h' => (once _ (eq h')).trans rv.symm⟩
  have eq : here v ≫ r = here p.site ≫ p.cut := by rw [here_comp, here_comp, rv]
  refine ⟨⟨_, l, r, v⟩, sq, eq, lands, ?_, ?_, chart⟩
  · change g ≫ Shape.wing (g.app v) = _
    rw [gx]
    exact ext_rat chart.charted (a.meadow _) _ _ fun w => (raw w).1
  · have := (cl.base sq).mono
    have := ((closed_site (a.meadow _) _).base hp.cuts).mono
    refine pullSite chart.domain hp.tChart.domain hp.chart.charted _ _ _ _ eq ?_
    intro w t e
    rw [here_app, here_app]
    have ew : r.app w = r.app v := (raw w).2 (by rw [e]; exact (hp.cuts.w_app t).symm)
    exact ⟨app_injective r ew.symm,
      app_injective p.cut (rv.symm.trans (ew.symm.trans e))⟩

@[expose] def brush (O : Layer S) {I : Type} (b : I → Badge S (baseAlg R.k)) :
    Set (S.atlas O.level (baseAlg R.k)) :=
  ratPt ⁻¹' (⋃ i, (b i).canopy O.level)

variable {I : Type} {b : I → Badge S (baseAlg R.k)}

omit [NeZero O.level] [ChartDimAPI R.k] in
lemma root_mem (i : I) : ratPt ((b i).low O.level) ∈ (b i).canopy O.level := by
  rw [← here_bpt]; exact mem_canopy _ _

lemma findQuiet [Finite I] (a : Yard O) (hb : Orchard b O.level) (i : I)
    (ex : x = (b i).low O.level) (hc : c.Sound ((b i).twigs O.level))
    {T} (op : IsOpen T) (site : ratPt x ∈ T)
    (alone : ∀ v ∈ T, v ∈ (b i).canopy O.level →
      ptMap (Shape.wing x) v = ptMap (Shape.wing x) (ratPt x) → v = ratPt x) :
    ∃ U, Quiet c (brush O b) U := by
  let C := ⋃ j : {j // j ≠ i}, (b j).canopy O.level
  have cl : IsClosed C := isClosed_iUnion_of_finite fun _ => closed_canopy ..
  refine ⟨_, (op.inter cl.isOpen_compl).preimage (continuous_ptMap c.base), ?_, ?_⟩
  · rw [Set.mem_preimage, ptMap_ratPt, hc.at_base]
    refine ⟨site, fun h => ?_⟩
    obtain ⟨⟨j, hj⟩, hj'⟩ := Set.mem_iUnion.mp h
    exact Set.disjoint_left.mp (hb.apart hj) hj' (by rw [ex]; exact root_mem i)
  · intro v hv t mem
    rw [Set.mem_preimage, ptMap_ratPt] at hv
    have z : ratPt (c.base.app v) ∈ (b i).canopy O.level := by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp mem
      by_cases h : j = i
      · exact h ▸ hj
      exact (hv.2 (Set.mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩)).elim
    rw [← here_bpt] at z
    have e : (Shape.wing x).app (c.base.app v) = c.W.app v := by
      rw [Comb.W, Space.comp_app, c.full_app_of_shift (hc.along v t z)]
      rfl
    rw [here_bpt] at z
    refine ⟨e, fun we => ?_⟩
    let := hc.raw.mono
    refine app_injective c.inc (Prod.ext (t.trans hc.at_time.symm) ?_)
    change c.base.app v = c.base.app c.site
    rw [hc.at_base]
    refine a.atlas.charted.ratPt_injective (alone _ hv.1 z ?_)
    erw [ptMap_ratPt, ptMap_ratPt, e, we, earth, here_app, Shape.wing, Space.comp_app,
      Shape.reeds_center]
    rfl

lemma desk (a : Yard O) (h : H.Stock f s m) (e : Set.range (ptMap H.map) = crowns O b)
    (hy : O.spBase.app y = x) (hx : x ∈ brush O b)
    {P} (hc : c.Sound P) (op : OpenImm c.cut)
    {U d} (q : Quiet c (brush O b) U) (hr : Reach M c U d) :
    ∃ (p : Pocket O c) (B : Booth M p) (t : Tag H p),
      p.Fit (O.spIncl.app y) ∧ B.Fit f ∧ t.Fit y ∧ B.Short d ∧ B.Localized s ∧
      PerfectQP B.U ∧ PerfectQP B.P ∧ PerfectQP B.F := by
  obtain ⟨p, hp, into, once⟩ := intoPocket a hc op hy q.op q.site
  obtain ⟨B, hb⟩ := exists_booth h.lies hp
  obtain ⟨qu, qp, qf⟩ := booth_qp h.lies hp hb
  have owned (z) : O.spBase.app (H.map.app z) ∈ brush O b := by
    have u := e.le ⟨ratPt z, rfl⟩
    rw [crowns, Set.mem_preimage, ptMap_ratPt, ptMap_ratPt] at u
    exact u
  obtain ⟨t, ht⟩ := tag a h q hp hy into once owned (by
    rw [e, crowns, Set.mem_preimage, ptMap_ratPt, hy]; exact hx)
  exact ⟨p, B, t, hp, hb, ht, short a h.lies hp hb hr into, localized h ht hb, qu.domain, qp, qf⟩

/-- The full stop locus (time and wing zero). -/
@[expose] def halt (c : Comb x) : Set c.X.Pt :=
  (ptMap c.time ⁻¹' Set.range (ptMap R.origin)) ∩
    (ptMap c.W ⁻¹' Set.range (ptMap (earth _ _)))

lemma halt_closed (a : Yard O) : IsClosed (halt c) :=
  ((closed_site a.line R.origin).pt.isClosed_range.preimage (continuous_ptMap _)).inter
    ((closed_site (a.meadow _) (earth _ _)).pt.isClosed_range.preimage (continuous_ptMap _))

omit [ChartDimAPI R.k] in
lemma halt_site {P} (hc : c.Sound P) : ratPt c.site ∈ halt c :=
  ⟨⟨ratPt (), by erw [ptMap_ratPt, ptMap_ratPt, hc.at_time]; rfl⟩,
    ratPt (), by erw [ptMap_ratPt, ptMap_ratPt, baseWing hc]⟩

lemma solitary (a : Yard O) {P} (hc : c.Sound P) {U} (q : Quiet c (brush O b) U)
    (i : I) {v : c.X.Pt} (u : v ∈ U) (stop : v ∈ halt c)
    (e : ptMap c.base v ∈ (b i).canopy O.level) :
    v = ratPt c.site := by
  have src := ((a.line.prod a.atlas).openImm hc.raw).charted
  have target := (halt_closed a (c := c)).inter
    ((closed_canopy (b i) O.level).preimage (continuous_ptMap c.base))
  have op := q.op.inter (src.isClosed_ratPt c.site).isOpen_compl
  by_contra h
  obtain ⟨x, ⟨u', bad⟩, ⟨t, w⟩, can⟩ :=
    src.exists_ratPt (op.isLocallyClosed.inter target.isLocallyClosed)
      ⟨v, ⟨u, h⟩, stop, e⟩
  rw [Set.mem_preimage, ptMap_ratPt] at t w can
  have pt := (PerfectQP.pt (k := R.k) R.p).charted
  obtain ⟨_, t⟩ := pt.exists_ratPt_lift a.line.charted t
  obtain ⟨_, w⟩ := pt.exists_ratPt_lift (a.meadow _).charted w
  exact bad (congrArg ratPt ((q.quiet x u' t.symm (Set.mem_iUnion.mpr ⟨i, can⟩)).2 w.symm))

/-- Any germ meeting an orbit only at its center induces a dimension estimate. -/
@[expose] def Prize (M : Farm O) (d : ℤ) : Prop :=
  ∀ {Z : Space R.k} (_ : Charted Z)
    (g : Z ⟶ S.atlas O.level) (z : pt R.k ⟶ Z)
    {s}, IsOpen s → bpt z ∈ s →
    (∀ v ∈ s, ∀ r : (S.gd O.level).arr.Pt, ptMap (S.gd O.level).src r = ptMap g v →
      ptMap (S.gd O.level).tgt r = ptMap g (bpt z) → v = bpt z) →
    ∃ T, IsOpen T ∧ bpt z ∈ T ∧
      ∀ v ∈ T, ∀ w, ptMap M.special.base w = ptMap g v →
        (dimCl w : WithBot ℕ∞) ≤ dimBound d

lemma prize_claim (a : Yard O) {P} (hc : c.Sound P)
    (hx : x ∈ brush O b) {U} (q : Quiet c (brush O b) U)
    {d} (prize : Prize M d) :
    ∃ T, Quiet c (brush O b) T ∧ Reach M c T d := by
  have src := ((a.line.prod a.atlas).openImm hc.raw).charted
  let j := (c.X.red (halt c)).ι
  have jj := src.red_closed (halt_closed a (c := c))
  have Z := src.red (halt_closed a (c := c)).isLocallyClosed
  obtain ⟨u, eu⟩ := Z.exists_ratPt_lift src (f := j) ((range_red _).ge (halt_site hc))
  let z := here u
  have ez : ptMap j (bpt z) = ratPt c.site := by
    rw [here_bpt, ptMap_ratPt, eu]
  obtain ⟨T, op, t, dim⟩ :=
    prize Z (j ≫ c.base) z (q.op.preimage (continuous_ptMap j))
      (by rw [Set.mem_preimage, ez]; exact q.site) (by
        intro v hv r s t
        apply jj.pt.injective
        rw [ez]
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        apply solitary a hc q i hv ((range_red _).le ⟨_, rfl⟩)
        rw [← ptMap_comp, ← s]
        have st : (S.gd O.level).Stable ((b i).canopy O.level) := stable_hull _ _
        rw [st r, t, ptMap_comp, ez, ptMap_ratPt, hc.at_base]
        exact hi)
  obtain ⟨V, ov, rfl⟩ := jj.pt.isEmbedding.isInducing.isOpen_iff.mp op
  refine ⟨_, ⟨q.op.inter ov, ⟨q.site, ez ▸ t⟩, fun x h => q.quiet x h.1⟩, ?_⟩
  intro v hv vt vw
  obtain ⟨w, rfl⟩ := (range_red (halt c)).ge ⟨vt, vw⟩
  rw [← ptMap_comp]
  exact dim w hv.2

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket
