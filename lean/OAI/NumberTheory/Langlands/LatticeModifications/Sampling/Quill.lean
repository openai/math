module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Dynamic
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.AltoChart

/-! # Arc of a dynamic stitch -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}

open Shape Scene

variable {c : Alto B i} {δ} {x : Touch ct c δ}
    {V : Finset c.K.Places} {J : Fount F}
    {Γ : CFF.Frame F.K V J.A} {e : ℝ}

structure Quill (x : Touch ct c δ) (J : Fount F) (Γ : CFF.Frame F.K V J.A) (e : ℝ) where
  y : c.a.A ⟶ J.Q.pool
  path : C.Path J.A
  sub : c.L ⊆ V
  follows : path.Follows c.b.backdrop Γ sub e
  param : y c.a.clock = algebraMap F.K J.B ct.t
  raw : (S.atlas _).map y c.paper = (S.forget le_top).app path.tune.raw
  close (g) : g ∈ c.gens → J.Q.pn (y g - c.color sub J Γ (c.g g)) ≤ Real.exp (-e)
  lift : y ≫ (F.eval J.z).bar = x.lift ≫ F.osc.intoPool
  center : path.evalTune J.z = x.f.mer

variable (q : Quill x J Γ e)

def Quill.arc : c.chart.Arc ct V e where
  A := J.A
  sub := q.sub
  Γ := Γ
  path := q.path
  y := q.y
  follows := q.follows
  param := (c.a.clock_eq q.y).symm.trans q.param
  raw := (c.map_paper _).symm.trans q.raw
  close := q.close

lemma Quill.through : q.arc.Through J.z x.cmd x.f.toFramed x.w := by
  refine ⟨q.center,?_⟩
  rw [←x.render]
  change Y.space.map (F.eval J.z).bar (Y.space.map q.y c.a.x) = _
  rw [←Y.space.map_comp,q.lift,Y.space.map_comp]; rfl

lemma Touch.time (x : Touch ct c δ) : x.lift c.a.clock = ct.t := by
  rw [c.a.clock_eq]
  change Y.timeSec.eval (c.a.point _) = _
  rw [x.render]
  exact ct.param ..

/-- Generators, camera and next wire. -/
def Alto.ink (c : Alto B i) : Set c.a.A :=
  insert (c.a.wire.val i) (c.gens ∪ Set.range (fun k => S.pixel k c.paper))

lemma Alto.ink_finite (c : Alto B i) : c.ink.Finite :=
  (c.gens.finite_toSet.union (Set.finite_range _)).insert _

lemma Touch.quill [ReadingAPI] [JetLiftAPI] (x : Touch ct c δ) (sub : c.L ⊆ V)
    (he : 2*e ≤ δ) {r : ℝ} (eq : e ≤ r) (med : 3 * (R.p : ℝ)^O.level * e ≤ r)
    (ctr : c.color sub J Γ ≫ (F.eval J.z).bar = x.loc ≫ F.osc.intoPool)
    (ready : c.b.backdrop.Ready Γ sub e)
    (y : c.a.A ⟶ J.Q.pool)
    (lift : y ≫ (F.eval J.z).bar = x.lift ≫ F.osc.intoPool)
    (time : y c.a.clock = algebraMap F.K J.B ct.t)
    (close : ∀ g ∈ c.ink, J.Q.pn (y g - c.color sub J Γ (c.g g)) ≤ Real.exp (-r)) :
    ∃ q : Quill x J Γ e, q.y = y := by
  obtain ⟨a,h,p,z⟩ := dynamic x sub Γ he ctr ready y lift
    (fun k => (close _ (.inr (.inr ⟨k,rfl⟩))).trans (Real.exp_le_exp.mpr (neg_le_neg med)))
  exact ⟨⟨_,a,_,h,time,p,fun _ hg =>
    (close _ (.inr (.inl hg))).trans (Real.exp_le_exp.mpr (neg_le_neg eq)),lift,z⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
