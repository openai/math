module

public import OAI.NumberTheory.Langlands.KiteSolar
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteDawn
import OAI.NumberTheory.Langlands.AG.Wing.Flash
import OAI.NumberTheory.Langlands.AG.Wing.Crowd

/-! # From wing conservation to daylight -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite

open Langlands
open _root_.CategoryTheory Langlands.AG Space Wing
variable {R : Roster} {S : Shape R} {l : ℕ} {T : Trait S}
  {ι : Type} {K : Kite S ι l} {n : ℕ+}

lemma Cargo.hinge_sq (U : K.Cargo T n) :
    IsPullback U.hinge.ds (U.hinge.dq ≫ U.hinge.p) U.cloak.S.map U.hinge.c := by
  have e : U.hinge.dq ≫ U.hinge.p = K.base.d.perfection R.p := by
    change K.base.dq.perfection R.p ≫ K.base.q.perfection R.p = _
    rw [← Hom.perfection_comp,K.base.dq_q]
  rw [e]
  exact (K.base.ds_isPullback.perfection R.p).of_iso (.refl _) (.refl _) (.refl _)
    (asIso (inv (S.script l))) rfl rfl rfl rfl

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def glint (r : ℚ) (X : Space R.k) : CH (X.perfection R.p) :=
  Cy.classMap _ (r • Cy.fundPerf R.p X)

structure Pledge (U : K.Cargo T n) : Prop where
  cut (r : ℚ) [AG.Good U.cloak.Q.space] :
    A.cap (𝟙 _) U.cloak.ray (glint r K.base.Q) = push U.hinge.dq (glint r K.base.D)
  joint (r : ℚ) [AG.Good U.cloak.S.space] (u : QIdeal.Stamp U.cloak.S.space)
    (h : u.ideal = U.e.ideal.pull (U.rs ≫ U.M.spIncl)) :
    A.pull U.hinge.ds (c1 u.L) = A.pull U.hinge.dq U.cloak.ray ∧
    (eulerAt u.sec U.hinge.ds).eval (glint r K.base.S) = glint r K.base.D

variable [ChartChow R.k]
  [FlatCyclesAPI R.k] [ChowModelAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k]
  [ECyAPI R.k] [ChartDimAPI R.k] [EulerOnAPI R.k]
  [WingAPI R.k R.p]

lemma day (hm : Morning S l) (h : K.Good T n)
    [PreirreducibleSpace (Layer.plain S l).space.Pt]
    {z : Cy (Layer.plain S l).space} (e : K.F.Ready (Nat.card (S.Full l)) z ((n:ℕ) : ℚ))
    (U : K.Cargo T n) (hp : Pledge U)
    (le : Nat.card ι ≤ Nat.card (S.Full l)) :
    Nonempty (Cloak.Daylight U.hinge (Nat.card ι)) := by
  have f := WingAPI.fresh R.p h.clean
  have b := WingAPI.bright (p := R.p) h.clean
  obtain ⟨r,hr⟩ := toss hm h e
  obtain ⟨t,w⟩ := WingAPI.conservation e
  let L := hr.solar hm h w f U
  obtain ⟨θ,y,ey,p,c⟩ := L.rise hm
  have := f.base.qp
  have := f.strict.qp
  have := f.center.qp
  have := f.bubble.qp
  have := f.joint.qp
  have hi := BProper.iso (inv (S.script l))
  have ps := perf_prop R.p f.proper_s
  have := hm.atlas.good
  refine ⟨{
    base := rfl
    sq := U.hinge_sq
    dim := L.dim
    atlas := hm.atlas.good
    strict := ps.comp hi
    center := (perf_prop R.p f.proper_c).comp hi
    bubble := w.proper.base e.foot.rq_isPullback
    spokes := perf_prop R.p f.proper_dq
    bound := ?_
    y := y
    θ := θ
    push := p
    clip := c
    x := glint r K.base.S
    z := glint r K.base.D
    grade_y := ECy.eval_grade _ y
    mass := ?_
    cut := ?_
    joint := hp.joint r
  }⟩
  · intro i d
    change grade (K.base.C.perfection R.p) i = ⊥
    apply grade_eq_bot
    intro x eq
    have a := (f.center.full R.p).bound x
    rw [eq,Nat.cast_sub le] at a
    change Cloak.massDim S l - _ < i at d
    rw [S.solar_dim] at d
    exact (not_lt_of_ge a d)
  · intro _
    change push (K.base.s.perfection R.p ≫ inv (S.script l))
      (Cy.classMap _ (r • Cy.fundPerf _ _)) = _
    rw [← Cy.classMap_push (ps.comp hi), Cy.push_comp ps hi,map_smul,b.push_s,
      map_smul,hr.mass]
  · intro _
    exact (congrArg _ ey).trans (hp.cut r)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite
