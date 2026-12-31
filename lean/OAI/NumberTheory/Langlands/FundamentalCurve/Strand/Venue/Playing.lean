module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Stands

/-! First venues out of stages; imprints over a point. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}


namespace Venue

variable {D : Venue L} {V : Set L.Pt}

structure Playing (D : Venue L) : Prop extends D.Plays where
  cheap {V : Set L.Pt} : Cell V → Cheap D.spot V

lemma playing_of_stage [Grid L] [EvalPointKit B.R]
    {p : Set L.Pt → B.R.Place} (S : Stage p) :
    ∃ D : Venue L, D.Playing ∧ D.spot = p := by
  have pick (V) : ∃ i : (p V).Eval → L.Pt, Cell V →
      (∀ e, (i e).toPoint = L.tangent e) ∧ Continuous i ∧ range i = closure V ∧
      (p V).rawLaw.map i = (eta L).restrict V := by
    by_cases c : Cell V
    · obtain ⟨A,h⟩ := S.lights c
      refine ⟨A.f,fun _ => ⟨?_,A.cont,h.range c,h⟩⟩
      exact fun e => Point.ext fun X => (A.read e X).trans
        (isTangent_restrict (realizer L).toMap (p V) e X).symm
    · exact ⟨fun _ => (Classical.arbitrary L.CompactPt).pt, fun h => (c h).elim⟩
  choose i h using pick
  choose b c k using cell_cover (L := L)
  have ex (x) : x ∈ range (i (b x)) := by
    rw [(h _ (c x)).2.2.1]
    exact subset_closure (k x)
  exact ⟨⟨p,i,b,fun x => (ex x).choose⟩, ⟨⟨S.compact, fun c => S.weight c,
    fun c => (h _ c).1, fun c => (h _ c).2.1, fun c => (h _ c).2.2.1,
    fun c => (h _ c).2.2.2,c,fun x => (ex x).choose_spec⟩, fun v => S.cheap v⟩, rfl⟩

lemma Plays.read_slope [EvalPointKit B.R] (P : D.Plays) (v : Cell V) (e X) :
    D.inlet V e X = e.slope ((realizer L).c X) 0 := by
  rw [P.tangent v]
  exact isTangent_restrict (realizer L).toMap _ e X

def Plays.lens [EvalPointKit B.R] (P : D.Plays) (v : Cell V) :
    Lens L (D.spot V) := ⟨_, P.cont v, P.read_slope v⟩

lemma Plays.fits [EvalPointKit B.R] (P : D.Plays) (v : Cell V) :
    (P.lens v).Fits V := P.imageLaw v

lemma Plays.inlet_ae [Grid L] (P : D.Plays) (v : Cell V) :
    ∀ᵐ e ∂(D.spot V).rawLaw, D.inlet V e ∈ V := by
  rw [show (D.spot V).rawLaw = D.law V from rfl,
    ← ae_map_iff (p := fun x => x ∈ V) (P.cont v).measurable.aemeasurable v.measurable,
    P.imageLaw v]
  exact ae_restrict_mem v.measurable

lemma Plays.inlet_in (P : D.Plays) (v : Cell V) (e) :
    D.inlet V e ∈ closure V := P.onto v ▸ mem_range_self e

variable [Grid L] [EvalPointKit B.R] [SlopeTensor B.R] [HavePointCore] {U : Set L.Pt}

lemma Plays.coprime [TotalOnKit B.R] (P : D.Plays) (v : Cell V) (u : Cell U)
    (d : Disjoint V U) : (D.spot V).Coprime (D.spot U) :=
  (P.fits v).coprime (P.fits u) v.measurable d

/-- Over a point in the cell the imprint gives full displacement,
even when reading from a different cell. -/
lemma Playing.full [Wind L] (P : D.Playing) (v : Cell V) (u : Cell U)
    {s : ℝ} (hs : 0 ≤ s) {f} (h : Imprints D.spot V s f)
    (z : L.Z) (e : (D.spot U).Eval) (he : z • D.inlet U e ∈ V) :
    f.B.rank * (z.scale * s) ≤
      e.trace ((realizer L).c ((gust z).c f.U.quot)) (z.scale * s) := by
  let X := (realizer L).c ((gust z).c f.U.quot)
  let t := z.scale * s
  change f.B.rank * t ≤ e.trace X t
  by_contra! bad
  let W := (z • ·) ⁻¹' V
  have w : Cell W := v.preimage z
  have openBad : IsOpen ((D.inlet U ⁻¹' W) ∩ {a | a.trace X t < f.B.rank * t}) :=
    (w.isOpen.preimage (P.cont u)).inter
      (isOpen_lt (Place.Eval.continuous_trace _ X t) continuous_const)
  obtain ⟨a,⟨aw,ab⟩,au⟩ := (Measure.dense_of_ae (P.toPlays.inlet_ae u)).inter_open_nonempty
    _ openBad ⟨e,he,bad⟩
  obtain ⟨J,j,aj,ju,jw⟩ := u.refine w au aw
  change a.trace X t < _ at ab
  have k := (P.cheap u).nest u zero_lt_one j ju
  have l := (P.toPlays.fits u).interior (P.toPlays.fits j) j.isOpen ju k aj
  have tp : 0 ≤ t := mul_nonneg z.scale_pos.le hs
  have d : Gauge.Deep X f.B.rank (D.spot J) t := h z J j jw
  obtain ⟨g,hg⟩ := (fare_gust z).sends f
  obtain ⟨b,hb⟩ := (fare_realizer L).sends g
  have r : b.B.rank = f.B.rank := hb.rank.trans hg.rank
  let i : IsoA X b.U.quot := ((realizer L).c.iso hg.iso.some).trans hb.iso.some
  have q := (b.below_lock_iff (v := D.spot J) tp).mpr (r.symm ▸ d.iso i)
  exact ab.not_ge (by
    rw [a.trace_iso i t, ← r]
    exact q.trace a tp (Place.loss_lock_of_one _ _ l tp))

end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
