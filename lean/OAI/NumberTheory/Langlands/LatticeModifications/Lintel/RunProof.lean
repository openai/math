module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.River
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
public import OAI.NumberTheory.Langlands.AG.Functor
public import OAI.NumberTheory.Langlands.AG.Slick
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound

/-!
# Running the slice
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel
open Wall AG Space

namespace Notch

open Langlands

section Shuffle

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  {X Y W A B : Space k} [Good X] [Good Y] [Good A]
  {z : pt k ⟶ W} (g : Op z)
  {w : X ⟶ W} {q : A ⟶ X} (s : IsPullback (toPt _) q z w)
  {f : Y ⟶ X} {j : B ⟶ A} {i : B ⟶ Y}

lemma shuffle (t : IsPullback i j f q) (α : Op f) (x : CH X) :
    g.act (t.flip.paste_horiz s) (α.eval x) = α.act t (g.act s x) :=
  g.comm α (.of_good _) s (.id_horiz _) t.flip x

lemma shuffle_flat [Orientation k] [FlatBasic k] (t : IsPullback i j f q)
    {d} (h : BFlat f d) (x : CH X) :
    g.act (t.flip.paste_horiz s) ((flatOp f).eval x) =
      (flatOp j).eval (g.act s x) := by
  rw [shuffle g s t, ← Op.base_eval, flatOp_base h]

end Shuffle

variable {R : Roster}

def curb {k} [Field k] (X : Space k) {W : Space k} (z : pt k ⟶ W) : X ⟶ X ×ₛ W :=
  prod.lift (𝟙 _) (toPt _ ≫ z)

lemma curb_pb {k} [Field k] (X : Space k) {W : Space k} (z : pt k ⟶ W) :
    IsPullback (toPt _) (curb X z) z prod.snd :=
  isPullback_of_app rfl (fun {_ _ _} _ h => congrArg Prod.fst h)
    fun _ _ y e => ⟨y.1, rfl, Prod.ext rfl e⟩

lemma curb_square {k} [Field k] {X W Y B : Space k} {z : pt k ⟶ W}
    {f : Y ⟶ X ×ₛ W} {i : B ⟶ Y} (h : IsPullback (toPt _) i z (f ≫ prod.snd)) :
    IsPullback i (i ≫ f ≫ prod.fst) f (curb X z) := by
  refine (IsPullback.of_right h ?_ (curb_pb X z)).flip
  exact hom_ext fun _ x => Prod.ext rfl (h.w_app x)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)] [ChartChowAPI R.k]
  [AngleLaw R] [MeadowQP R.toGround] {ι : Type} [Fintype ι]

omit [Orientation R.k] [AngleLaw R] in
lemma repEarth : BRep (earth R.toGround ι) :=
  have := (MeadowQP.pqp (G := R.toGround) ι).good
  .of_good _

lemma split :
    (R.meadowOp ι).thenAs (Booth.notch R ι) (Subsingleton.elim ..) = Op.unit _ :=
  letI := AngleLaw.meadow (R := R)
  (MeadowLaw.meadow _).then_divide repEarth _ _

lemma degree : (Booth.notch R ι).HasDegree (Fintype.card ι) := by
  let := AngleLaw.meadow (R := R)
  unfold Booth.notch
  have e : (Fintype.card ι : ℤ) = 0 - - (Fintype.card ι : ℤ) := by omega
  rw [e]
  exact (MeadowLaw.meadow _).divide_degree repEarth _ (Op.unit_degree _)

lemma click {X : Space R.k} [Good X] (c : CH X)
    [Good (X ×ₛ R.meadow ι)] :
    (Booth.notch R ι).act (curb_pb ..)
        ((R.meadowOp ι).act (prod.isPullback ..).flip c) = c := by
  have := (MeadowQP.pqp (G := R.toGround) ι).good
  refine (Op.thenAs_act _ _ (BRep.of_good _) repEarth _ _ (rfl : _ = 𝟙 X)
    (e := Subsingleton.elim ..) (.id_vert (toPt X)) c).symm.trans ?_
  rw [split, Op.unit_act]

end Notch

variable {R : Roster} {S : Shape R}

variable [ChartedAPI R.k] [MeadowQP R.toGround]

lemma lineQP : PerfectQP R.line :=
  (MeadowQP.pqp _).openImm (.of_isIso R.lineMeadow.hom)

lemma rawQP {l : ℕ} [NeZero l] :
    PerfectQP (R.line ×ₛ S.atlas l) :=
  lineQP.prod Shape.flightPQP

lemma streamQP (ι : Type) [Finite ι] : PerfectQP (R.line ×ₛ R.meadow ι) :=
  lineQP.prod (MeadowQP.pqp _)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)] [ChartChowAPI R.k]
  [AngleLaw R] [FlatBasic R.k] [Slick R.k]
  {O : Layer S} [NeZero O.level] {x : S.atlas O.level (baseAlg R.k)}
  {c : Comb x} {p : Pocket O c} {y : O.space (baseAlg R.k)}

omit [AngleLaw R] in
lemma Pocket.mend (hc : OpenImm c.inc) (ho : c.Oriented) (hp : p.Fit y) (h : O.Valid) :
    BFlat (p.localize ≫ c.cut) 0 ∧
    O.rawClass p.layer = ((S.loomOp _).thenAs (flatOp (p.localize ≫ c.cut))
      (Subsingleton.elim .. : _ = toPt _)).eval (ptClass _) := by
  have l := hp.chart.domain
  have i := rawQP (S := S) (l := O.level)
  have := l.good
  have := i.good
  have := (i.openImm hc).good
  have := ((streamQP _).prod (MeadowQP.pqp _) :
    PerfectQP ((R.line ×ₛ R.meadow S.Rung) ×ₛ R.meadow (S.Wing O.level))).good
  have := hc.mono
  have sq : IsPullback (𝟙 _) p.localize (p.layer ≫ O.forget) c.inc :=
    .of_horiz_isIso_mono ⟨by rw [hp.localizes, Category.id_comp]⟩
  have u := (Slick.et_bsmooth l i (h.etale hp.chart)).flat.base sq
  have v := ho.op.bsmooth.flat
  refine ⟨u.comp v, ?_⟩

  rw [Layer.rawClass, ← flatOp_thenAs hc.bsmooth.flat u hp.localizes,
    ← flatOp_thenAs v u rfl,
    ← Op.assoc _ _ _ (.of_good _) hc.bsmooth.rep u.rep (Subsingleton.elim .. : _ = toPt _)
      (Subsingleton.elim ..),
    ← Op.assoc _ _ _ (.of_good _) v.rep u.rep (Subsingleton.elim .. : _ = toPt _)
      (Subsingleton.elim ..), ho.compat]

lemma Pocket.click [Good p.E] (hc : OpenImm c.inc) (ho : c.Oriented)
    (hp : p.Fit y) (h : O.Valid) :
    (Booth.notch R _).act hp.cuts (O.rawClass p.layer) = p.water := by
  obtain ⟨u, e⟩ := Pocket.mend hc ho hp h
  let X := R.line ×ₛ R.meadow S.Rung
  let ι := S.Wing O.level
  have a : PerfectQP X := streamQP _
  have := a.good
  have := (a.prod (MeadowQP.pqp ι)).good
  have s : IsPullback p.cut p.aim (p.localize ≫ c.cut)
      (Notch.curb X (earth _ _)) := Notch.curb_square (i := p.cut) (f := p.localize ≫ c.cut) hp.cuts
  rw [e, Op.thenAs_eval _ _ _ u.rep, Pocket.water,
    Op.thenAs_eval _ _ _ (u.rep.base s)]
  refine (Notch.shuffle_flat _ (Notch.curb_pb ..) s u _).trans ?_
  rw [Shape.loomOp, Op.thenAs_eval _ _ _ (.of_good _), Op.base_eval, Notch.click]

theorem run : RunAPI S where
  normalized hc ho _ _ _ hf _ _ hp _ _ h _ θ := by
    constructor
    · rw [S.overhead_eq]
      exact Notch.degree h.wing (ECy.eval_grade _ θ)
    · intro _ _ V T' v hv j u s β e
      have := hv.good
      have := Notch.repEarth h.wing
      have hb := hp.chart.base hf.proper.rep h.ambient
      have r := ECy.compat (hv.comp hb.etale) hb v rfl θ
      have d := (Slick.et_bsmooth hv.domain hb.domain hv.etale).flat
      rw [Slick.et_flat] at r
      rw [Slick.et_flat, Booth.Fit.slice,
        ← Notch.shuffle_flat _ h.wing s d, r, e, ← Pocket.click hc ho hp hf.layer]
      exact Notch.shuffle _ hp.cuts (s.paste_vert h.square) β _

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
