module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Flow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound

/-!
# Reading Flow on charts

Companion to the full-incidence pushforward formula with layer change.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  {S : Shape R} {O P : Layer S}

namespace Layer.Map

variable (f : P.Map O) {Y : Space R.k} (b : Y ⟶ O.sp)

/-- Incidence (or exchange) raised to new raw frame level. -/
abbrev bank := pb (S.forget f.le) (b ≫ O.spBase)

def runnel : pb f.sp b ⟶ f.bank b :=
  pb.lift (pb.fst .. ≫ P.spBase) (pb.snd ..) (by
    rw [Category.assoc,f.spBase_comm,← Category.assoc, (pb.isPullback ..).w,
      Category.assoc])

end Layer.Map

namespace Model.Map

variable {T U : Trait S} {M : Model O T} {N : Model P U}
  {Y : Space R.k} [Good Y] {g : M.special.space ⟶ Y} {b : Y ⟶ O.sp}

/-- Chartwise cycle formula at height of the measuring frame.

For each target chart u on Y raised along layers, and source chart v its
pullback on measuring model.
-/
structure Pour (a : N.Map M) (w : g ≫ b = M.special.map)
    (β : Op (S.forget a.layer.le)) (y : CH Y) : Prop where
  bank : PerfectQP (a.layer.bank b)
  size : DimLE (a.layer.bank b) (P.fdim S.dim)
  levels {A B : Space R.k} (u : A ⟶ pb a.layer.sp b) (v : B ⟶ N.special.space)
      (d : B ⟶ A) (s : IsPullback v d (a.delta w) u) (hu : PQPChart u) :
    PQPChart v ∧
    DimLE A (P.fdim S.dim) ∧ DimLE B (P.fdim S.dim) ∧
    BProper d ∧ Etale (u ≫ a.layer.runnel b) ∧
    push d (ECy.eval v N.surge) =
      etPull (u ≫ a.layer.runnel b) (β.act (pb.isPullback ..) y)

variable [ECyAPI R.k] [ChartDimAPI R.k] [Brooke.Sound R] [RiseAPI R]

lemma Flow.pour {a : N.Map M} {w : g ≫ b = M.special.map}
    {β : Op (S.forget a.layer.le)} {y : ECy Y (O.fdim S.dim)}
    (h : a.Flow w β y) (hb : S.RiseOp a.layer.le β)
    (hq : PerfectQP Y) (hd : DimLE Y (O.fdim S.dim))
    (hv : N.skiff.Valid) (ho : O.Valid) (hl : 0 < O.level) :
    a.Pour w β (ECy.eval (𝟙 _) y) := by
  have : NeZero O.level := ⟨hl.ne'⟩
  have : NeZero P.level := ⟨hv.high.ne'⟩
  let t := pb.isPullback (S.forget a.layer.le) (b ≫ O.spBase)
  have e : O.fdim S.dim - P.fdim S.dim = S.overhead O.level - S.overhead P.level :=
    add_sub_add_right_eq_sub ..
  have kd := (Brooke.Sound.room S a.layer.le).dim t hq.charted hd
  rw [← e, sub_sub_cancel] at kd
  have r : PQPRep (S.forget a.layer.le) :=
    (Brooke.Bay.raw ..).rep (Brooke.Bay.raw ..).charted _
  have kq := r t hq
  obtain ⟨hm,hr⟩ := (a.layer.rises ho hv.layer hl).via (pb.isPullback ..)
    hq.charted t (a.layer.runnel b) rfl rfl
  refine ⟨kq,kd,?_⟩
  intro A B u v d s hu
  have vu := hu.base h.proper.rep s
  refine ⟨vu,hu.dimLE h.charted h.dim,vu.dimLE hv.fertile.stage.charted hv.fertile.spdim,
    (h.proper.base s).bproper_of_target hu.domain,(hm hu).etale,?_⟩
  rw [← ECy.eval_push h.proper hu s, h.push, hr hb.degree hd e, hm.eval_pull hu,
    ← ECy.etPull_eval_id kq (hm hu)]
  have deg : β.HasDegree (O.fdim S.dim - P.fdim S.dim) := e ▸ hb.degree
  rw [ECy.eval_cap hq.charted kq.charted (r.base t) kd (deg.base t)
    hq.chart (.id_horiz _), Op.base_act]

end Model.Map

omit [ChartChow R.k] in
lemma Shape.foam_riseOp (S : Shape R) [AngleLaw R]
    {m l : ℕ} [NeZero m] [NeZero l] (h : (m : ℕ∞) ≤ l) :
    S.RiseOp h (S.forgetOp h) := by
  refine ⟨S.forgetOp_degree _, ?_⟩
  intros; rw [Op.chain, (S.sound_forget _).eval]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
