module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Water
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.RiseProof

/-!
# Water laws on the linear strand
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

variable {R : Roster} {S : Shape R}
variable {O : Layer S}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable [Gauge R]
variable [NeZero O.level]

omit [ChartChow R.k] [Good (pt R.k)] in
lemma strand_degree (O : Layer S) [NeZero O.level] :
    O.totalWaterOp.HasDegree (-(O.fdim S.dim + 1)) :=
  box_degree (prod.isPullback ..) Gauge.line (Gauge.raw ..) (add_comm ..)

abbrev strandWater (O : Layer S) [NeZero O.level] :=
  waterOf O.totalWaterOp (O.fdim S.dim + 1)

abbrev rawWater (S : Shape R) (l : ℕ) [NeZero l] :=
  waterOf (S.atlasOp l) (S.overhead l + S.dim)

omit [Gauge R] in
lemma stream_def : O.streamWater = ECy.pull O.forget (strandWater O) :=
  dite_eq_left (show NeZero O.level from inferInstance)


variable [Sound R] [ChartDimAPI R.k]
variable [ECyAPI R.k] [ChowPointAPI R.k]

lemma strand_tick (O : Layer S) [NeZero O.level] :
    ECy.cap ((tick R).base (origin_pb S O.level)) _ (strandWater O) =
      rawWater S O.level := by
  let := (Bay.line (R := R)).good
  let := (Bay.raw S O.level).good
  have e : O.totalWaterOp.chain ((tick R).base (origin_pb ..)) = S.atlasOp O.level := by
    have r : Rect (toPt (S.atlas O.level)) (𝟙 _) := .id_vert _
    have h := boxOp_left (prod.isPullback ..) r (lineOp R) (S.atlasOp O.level)
      (.of_good _) (.of_good _) (tick R) (.of_good _) (origin_pb S O.level).w rfl
    refine h.symm.trans ?_
    erw [Gauge.cancel,boxOp, show (S.atlasOp O.level).base r.flip = _ from Op.base_id _]
    exact Op.unit_thenAs _ (.of_good _)
  rw [strandWater, cap_water (Bay.strand ..) (Bay.raw ..)
    (Sound.raw_dim ..) (strand_degree O) _, e]
  · rw [show O.fdim S.dim + 1 - (S.overhead O.level + S.dim) = 1 by
      unfold Layer.fdim; omega]
    exact Gauge.tick_degree.base _


variable {O' : Layer S} [NeZero O'.level]

lemma strand_rise (f : O'.Map O) {β : Op (S.forget f.le)} (h : S.RiseOp f.le β) :
    ECy.cap (β.base (skein_pb S f.le)) _ (strandWater O) = strandWater O' := by
  let := (Bay.line (R := R)).good
  let := (Bay.raw S O.level).good
  let := (Bay.raw S O'.level).good
  have e : O.totalWaterOp.chain (β.base (skein_pb S f.le)) = O'.totalWaterOp := by
    have hh := boxOp_left (prod.isPullback ..).flip (prod.isPullback ..).flip
      (S.atlasOp O.level) (lineOp R)
      (.of_good _) (.of_good _) β (.of_good _) (skein_pb S f.le).w rfl
    rw [boxOp_flip (prod.isPullback ..) _ _ (.of_good _) (.of_good _),
      boxOp_flip (prod.isPullback ..) _ _ (.of_good _) (.of_good _),
      (pt_duality _).ext (h.eval)] at hh
    exact hh.symm
  rw [strandWater, cap_water (Bay.strand ..) (Bay.strand ..)
    (strand_dim ..) (strand_degree O) _, e]
  rw [show O.fdim S.dim + 1 - (S.overhead O'.level + S.dim + 1) =
    S.overhead O.level - S.overhead O'.level by unfold Layer.fdim; omega]
  exact h.degree.base _


variable [MiniEtaleAPI R.k]

lemma stream_tick (ho : O.Valid) :
    ECy.cap ((tick R).base (fibre_pb O)) _ O.streamWater =
      ECy.pull O.spBase (rawWater S O.level) := by
  have d : ((tick R).base (origin_pb S O.level)).HasDegree
      (O.fdim S.dim + 1 - (S.overhead O.level + S.dim)) := by
    rw [show O.fdim S.dim + 1 - (S.overhead O.level + S.dim) = 1 by
      unfold Layer.fdim; omega]
    exact Gauge.tick_degree.base _
  rw [stream_def, ← strand_tick O, (mini ho).pull_cap (sp_mini ho)
    (Bay.strand ..).charted (Bay.raw ..).charted ho.charted (sp_charted ho)
    ((Bay.raw ..).rep (Bay.strand ..).charted _) (Sound.raw_dim ..) d (base_pb O).flip,
    Op.base_base]
  rfl

lemma stream_rise (ho : O.Valid) (ho' : O'.Valid)
    (f : O'.Map O) (he : f.e = 1) {β : Op (S.forget f.le)} (h : S.RiseOp f.le β) :
    (total f β).cap _ O.streamWater = O'.streamWater := by
  have sq := total_square f ho ho' he
  obtain ⟨W,a,b,t⟩ := obtain_pb (skein S f.le) O.forget
  obtain ⟨i,ia,ib⟩ := t.exists_lift _ _ (skein_comm f he)
  have s : IsPullback (a ≫ prod.snd ..) b (S.forget f.le) O.base :=
    t.paste_horiz (skein_pb S f.le)
  have e : i ≫ a ≫ prod.snd .. = O'.base := by rw [← Category.assoc,ia]; rfl
  have hi := sq.gap s i e ib
  have ha := (mini ho).base ho.charted (Bay.strand ..).charted (Bay.strand ..).charted t.flip
  have d : O.fdim S.dim + 1 - (O'.fdim S.dim + 1) =
      S.overhead O.level - S.overhead O'.level := by unfold Layer.fdim; omega
  have db : (β.base (skein_pb S f.le)).HasDegree
      (O.fdim S.dim + 1 - (O'.fdim S.dim + 1)) := by rw [d]; exact h.degree.base _

  rw [total, sq.cap h.degree s i e ib (space_dim ho) d, stream_def, stream_def,
    ← ia, hi.pull_comp ha, ← strand_rise f h,
    (mini ho).pull_cap ha (Bay.strand ..).charted (Bay.strand ..).charted ho.charted
      (sq.room.charted s ho.charted) ((forget_rep f).base (skein_pb S f.le))
      (strand_dim ..) db t, Op.base_base]
  rfl

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
