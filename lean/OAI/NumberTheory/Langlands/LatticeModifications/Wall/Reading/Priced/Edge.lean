module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas.WheelCap
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! Cut comparison between an ambient raw envelope and a screen stage.
```
X ---> T ---> Y
       |      |
       v      v
       O ---> atlas
```
T the pullback. Extend a cycle by push X→T, then project to Y.
Cut on Y by an operation into a thin raw stage Y'. Its mass
is computed after cut on X into a thin screen stage.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

open AG Space _root_.CategoryTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [ECyAPI R.k] [Steam R.k] [RiseAPI R]
  {S : Shape R} [S.Canvas] [S.BedAPI] [S.CanopyAPI]
  {D : Setting R} {O : Layer S} [NeZero O.level]
  {r : Reading D O} {ν : D.Trace} {M : r.WeightAtlas ν}
  {X T Y X' Y' : Space R.k}

lemma Priced.edge {μ} (priced : r.Priced ν μ) (ho : O.Valid)
    (d : M.Dispersion)
    {g : Y ⟶ S.atlas O.level} {f : T ⟶ O.sp} {a : T ⟶ Y}
    (s : IsPullback f a O.spBase g)
    (hy : PerfectQP Y)
    (hx : Charted X) {u : X ⟶ T} (hu : ClosedImm u)
    {n} (z : ECy X n) {w : d.I → ECy Y n}
    (hw : ∀ i, M.Gauges (d.l i) f g a (ECy.push u z) (w i))
    {j : Y' ⟶ Y} {k : X' ⟶ X} {b : X' ⟶ Y'}
    (sq : IsPullback b k j (u ≫ a))
    (low : Cup.Thin (S.gd O.level) (S.overhead O.level) (j ≫ g))
    (high : Cup.Thin O.spAct.gd (S.overhead O.level) (k ≫ u ≫ f))
    {α : Op j} (ha : α.HasDegree (n - S.overhead O.level)) :
    μ.mass (k ≫ u ≫ f) (ECy.cap (α.base sq) (S.overhead O.level) z) =
      ∑ i, d.c i * (S.rawDegree O.level).mass (j ≫ g)
        (ECy.cap α (S.overhead O.level) (w i)) := by
  have ht := ho.bed.charted.pullback hy.charted (S.bed _).charted s
  have qy := (PQPProper.of_closedImm low.charted (S.bed _).charted low.closed).rep.domain
    (Shape.Canvas.pqp _)
  have hj := qy.rep hy.charted j
  have t := pb.isPullback j a
  have s' := t.flip.paste_horiz s
  have ht' := lifted_thin ho s' low
  have w' := fun i => (hw i).cap ho t hy qy low.dim ht'.dim ha
  obtain ⟨u',p,e⟩ : ∃ u', IsPullback u' k (pb.snd j a) u ∧ u' ≫ pb.fst j a = b := by
    have e : b ≫ j = (k ≫ u) ≫ a := by rw [sq.w,Category.assoc]
    refine ⟨_, IsPullback.of_right ?_ (t.lift_snd _ _ e) t,t.lift_fst ..⟩
    rw [t.lift_fst]
    exact sq
  subst b
  rw [← priced.average ho d s' low w',
    ECy.cap_push ht ht'.charted hx high.charted (hj.base t) ht'.dim high.dim
      (ha.base t) (.of_closedImm hx ht hu) p,Op.base_base,
    priced.push ho ht' u' (ChartedAPI.closed_base hu p.flip) ?_,
    ← Category.assoc u',p.w,Category.assoc]
  rw [← Category.assoc u',p.w,Category.assoc]
  exact high

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
