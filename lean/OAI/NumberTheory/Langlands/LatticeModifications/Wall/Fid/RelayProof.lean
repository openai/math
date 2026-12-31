module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.HingeRelay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Soundings
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Aperture
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cross
import OAI.NumberTheory.Langlands.AG.Space.FiberSpot
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Spread

/-! Comparing on a common family of edits. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
  {l : ℕ} [NeZero l] {X A : Space R.k}
  {i : A ⟶ S.atlas l} {g : X ⟶ A}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

private theorem through [ChartDimAPI R.k] (cx : Charted X) (h : Calibration S (g ≫ i))
    (qa : PerfectQP A) (x : X (baseAlg R.k)) :
    ∃ (U : Space R.k) (_ : Good U) (u : U ⟶ X) (y : U (baseAlg R.k)),
      PQPChart u ∧ u.app y = x ∧
        IsPullback (𝟙 _) (spot y) (spot (g.app x)) (u ≫ g) := by
  obtain ⟨U, u, hu, y, rfl⟩ := h.through x
  have cu := hu.domain.charted
  have hg : RatFin g := RatFin.of_comp (g := i) h.finite
  have fin := (RatFin.of_etale cu cx hu.etale).comp hg
  have := hu.domain.qcSepScheme
  have := qa.qcSepScheme
  obtain ⟨V, v, o, hv, e, s⟩ := restrict_fiber_spot qa.charted
    (PerfectQP.pt ..) hu.domain QcSepScheme.separated QcSepScheme.separated
    (fin.isolated cu qa.charted y)
  let z : V (baseAlg R.k) := o.app ()
  have hz : o = spot z := by
    refine Eq.trans ?_ (spot_comp _ o)
    erw [Subsingleton.elim (spot _) (𝟙 _), Category.id_comp]
  rw [hz, spot_comp] at e s
  have ey : v.app z = y := cu.ratPt_injective (by rw [← spot_bpt, ← spot_bpt, e])
  have cv : PQPChart v := ⟨hu.domain.openImm hv, hv.etale⟩
  have c := cv.comp hu.etale
  obtain ⟨_, p⟩ := h.action
  exact ⟨V, (h.chart _ p _ c z).choose, _, z, c, by rw [comp_app, ey], s⟩

private theorem read [ChartDimAPI R.k] [Good A] [Mono i]
    (cx : Charted X) (h : Calibration S (g ≫ i))
    (k : Calibration S i) (qa : PQPChart (𝟙 A))
    (b : Badge S (baseAlg R.k)) (x) (hb : b.low l = (g ≫ i).app x)
    (c) (one : S.wingNumber i c (g.app x) = 1) :
    ReadsVia S (g ≫ i) g x c := by
  obtain ⟨Q, q⟩ := k.action
  obtain ⟨_, ⟨t⟩, reads, _⟩ := k.chart Q q _ qa (g.app x)
  have rd (r) : Chamber.Reads r c 1 := (reads ..).mpr one.symm
  refine ⟨through cx h qa.domain x, ?_, ?_⟩
  · by_contra! zero
    have rz : t.Reads c 0 := ⟨(rd t).1, fun β => by rw [zero_smul]; exact zero β⟩
    exact zero_ne_one (((reads ..).mp rz).trans one)
  intro U _ u y hu e s z β
  subst x
  obtain ⟨P, p⟩ := h.action
  obtain ⟨_, ⟨w⟩, reads', _⟩ := h.chart P p _ hu y
  let r : Chamber Q (𝟙 A) (g.app (u.app y)) := {
    L := w.L
    i := w.i
    chart := w.chart
    o := w.o
    origin := w.origin
    g := w.g ≫ u ≫ g
    fiber := w.fiber.paste_horiz s
    good := w.good
    edit := by
      intro T v
      refine app_injective i ?_
      change (g ≫ i).app (u.app (w.g.app v)) = _
      rw [w.edit, h.track _ _ hb _ p]
      exact (k.track _ _ hb _ q _ _).symm
  }
  have rz := (reads' w z _).mpr rfl
  have := w.good
  rw [← Op.base_eval, rz.2, (rd r).2, one_smul, Op.base_act]

public theorem relay [ChartDimAPI R.k] [S.BedAPI] [S.WeightLaw]
    (s : Soundings S) (ap : ApertureRule S) : Relay S := by
  intro l _ X f cx d ir h
  have image : ∃ (A : Space R.k) (g : X ⟶ A) (i : A ⟶ S.atlas l),
      Cup.Thin (S.gd l) (S.overhead l) i ∧ IrreducibleSpace A.Pt ∧ g ≫ i = f := by
    obtain ⟨_, p⟩ := h.action
    have k : S.Stand f := ⟨cx, d, _, _, p.actor_cart⟩
    obtain ⟨g, e⟩ := cx.reduced.exists_red_lift f subset_closure
    refine ⟨_, g, _, k.closure_thin, ?_, e⟩
    apply spread_irred k.closure_thin.closed.pt.isInducing
    rw [range_red]; exact (k.eye ir).irred
  obtain ⟨A, g, i, t, ia, rfl⟩ := image
  have := t.closed.mono
  obtain ⟨_, _, cart⟩ := (Shape.Stand.raw t).cart
  obtain ⟨Q, q, _⟩ := S.action_cart cart
  have k := s.diviner t.charted t.dim ia Q q
  obtain ⟨a⟩ := k.points
  obtain ⟨b, e⟩ := k.badges a
  obtain ⟨_, qa, _⟩ := ap t ia b a e
  refine ⟨A, ‹_›, g, i, qa, t, ia, rfl, fun b' x hx => ?_⟩
  obtain ⟨c, one, _⟩ := k.unit (g.app x)
  refine ⟨c, ?_, read cx h k qa b' x hx c one⟩
  obtain ⟨_, _, _, w⟩ := k.chart Q q _ qa (g.app x)
  have m : S.wingMoment i (g.app x) c = 1 := (w c).symm.trans one
  rw [(S.weight l).formula t ia (g.app x) _ hx, m, Rat.cast_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
