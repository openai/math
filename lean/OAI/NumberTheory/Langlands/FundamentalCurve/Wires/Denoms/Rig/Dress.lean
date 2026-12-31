module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ribbon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Lands
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Configure
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StableWire
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Seeds

/-!
# Dressing a commuting family by stage observables
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig

open Shadow
open scoped Ac
variable {G : Ground} {A : Arena G} {c : Context G.Z} {ι : Type}
variable {k : Type} [Field k] {W : Wires A k} {D : W.Denoms} {X : W.C}
variable (r : D.Rig) [W.Laws] [D.Laws] [G.LambdaRules] [A.Top]

public lemma ray_ext (u : RayGrid G c ι) {Y : W.C} {a b : c.Pose → Mor X Y}
    (ha : D.Background c a) (hb : D.Background c b)
    (h : ∀ i, a (u.pose i) = b (u.pose i)) : a = b :=
  funext fun p => by
    obtain ⟨i,z,rfl⟩ := u.covers p
    rw [ha.covariant.equivariant,hb.covariant.equivariant,h]

omit [G.LambdaRules] in
public lemma ray_pos (u : RayGrid G c ι) : 0 < c.n :=
  let ⟨l,_⟩ := u.normal
  Fin.pos l.1

public theorem dress (u : RayGrid G c ι) (hx : 0 < W.size X)
    {α : Type} (m : α → ι → W.End X)
    (hb : ∀ x, D.Ribbon u (fun i => KEnd.hom (m x i)))
    (hc : ∀ x y i, Commute (m x i) (m y i)) :
    ∃ f, r.F.Lands f ∧ ∀ x, ∃ a : r.g.Chart c,
      ∀ i, r.g.read (u.pose i) a = f (m x i) := by
  choose b hb he using hb
  obtain ⟨i,hi,_⟩ := r.P.fresh_finset ∅ ⟨X,hx⟩
  let w := r.P.single _ i hi
  let stage := r.g.stage c
  let p (x : α) (t : c.Pose) := r.F.put w (b x t)

  have hp : ∀ a ∈ Set.range p, a ∈ stage.bg {i} := by
    rintro _ ⟨x,rfl⟩
    rw [← (show w.rows = {i} by simp [w])]
    exact (r.bg (ray_pos u) w).mpr (hb x)
  have k : ∀ a ∈ Set.range p, ∀ d ∈ Set.range p, Commute a d := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    have e := ray_ext u ((hb y).seq (hb x)) ((hb x).seq (hb y)) (fun j => by
      rw [he, he]
      exact congrArg KEnd.hom (hc x y j))
    refine funext fun t => ?_
    change p x t * p y t = p y t * p x t
    dsimp only [p]
    rw [← r.good.seq, ← r.good.seq, show b y t ≫ₐ _ = _ from congrFun e t]
  obtain ⟨z,-,h⟩ := stage.fresh_observables _ hp k _ (Pool.finite_small ∅)
  refine ⟨r.good.toSound.place (w.move z), ?_, ?_⟩
  · exact Frame.Lands.of_word (w.move z) (fun _ => rfl)
  intro x
  refine ⟨(h _ ⟨x,rfl⟩).chart,fun j => ?_⟩
  change r.m.move z (r.F.put w (b x (u.pose j))) = _
  rw [r.good.move,he]; rfl

variable {J : Type}

omit [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] in
/-- A set of poses separates wire background endomorphisms. -/
@[expose] public def Screens (D : W.Denoms) (p : J → c.Pose) : Prop :=
  ∀ ⦃X : W.C⦄ ⦃a b : c.Pose → Mor X X⦄, D.Background c a → D.Background c b →
    (∀ j, a (p j) = b (p j)) → a = b

public lemma screens_ray (u : RayGrid G c ι) : Screens D u.pose :=
  fun _ _ _ => ray_ext u

public theorem screens_bg (hc : 0 < c.n) {p : J → c.Pose} (hp : Screens D p)
    {x y : c.Pose → r.g.R} {I N} (hx : x ∈ (r.g.stage c).bg I)
    (hy : y ∈ (r.g.stage c).bg N) (he : ∀ j, x (p j) = y (p j)) : x = y := by
  classical
  obtain ⟨w, hw⟩ := r.P.exists_word (I ∪ N)
  obtain ⟨a,ha,rfl⟩ := r.lift hc w
    ((r.g.stage c).mono (show I ≤ w.rows by rw [hw]; exact Finset.subset_union_left) hx)
  obtain ⟨b,hb,rfl⟩ := r.lift hc w
    ((r.g.stage c).mono (show N ≤ w.rows by rw [hw]; exact Finset.subset_union_right) hy)
  rw [hp ha hb (fun j => r.good.inj w (he j))]

public lemma screens_chart (hc : 0 < c.n) {p : J → c.Pose} (hp : Screens D p)
    (x y : r.g.Chart c) (he : ∀ j, r.g.read (p j) x = r.g.read (p j) y) : x = y := by
  obtain ⟨_, hx⟩ := x.property
  obtain ⟨_, hy⟩ := y.property
  exact Subtype.ext (r.screens_bg hc hp hx.bg hy.bg he)

public lemma lands_bg (hc : 0 < c.n) {f : W.End X →ₐ[k] r.m.R} (hf : r.F.Lands f)
    {a : c.Pose → W.End X} (ha : D.Background c (fun p => KEnd.hom (a p))) :
    ∃ I, f ∘ a ∈ (r.g.stage c).bg I := by
  obtain ⟨w,Y,e,_,h,t⟩ := hf
  refine ⟨w.rows,?_⟩
  unfold Function.comp
  simp_rw [t]
  exact (r.bg hc w).mpr ((ha.wr Y).transport e e h h)


public lemma separates (u : RayGrid G c ι) {pick : J → ι}
    (hp : Screens D (u.pose ∘ pick))
    {f : W.End X →ₐ[k] r.m.R} (hf : r.F.Lands f)
    {m : ι → W.End X} (hb : D.Ribbon u (fun i => KEnd.hom (m i)))
    {x : r.g.Chart c} (he : ∀ j, r.g.read (u.pose (pick j)) x = f (m (pick j))) :
    ∀ i, r.g.read (u.pose i) x = f (m i) := by
  obtain ⟨a,ha,t⟩ := hb
  let b : c.Pose → W.End X := a
  have tb (i) : b (u.pose i) = m i := KEnd.ext (t i)
  obtain ⟨_,hx⟩ := x.property
  obtain ⟨_,hb⟩ := r.lands_bg (ray_pos u) hf (a := b) ha
  have e := r.screens_bg (ray_pos u) hp hx.bg hb (fun j => (he j).trans
    (congrArg f (tb (pick j)).symm))
  exact fun i => (congrFun e (u.pose i)).trans (congrArg f (tb i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig
