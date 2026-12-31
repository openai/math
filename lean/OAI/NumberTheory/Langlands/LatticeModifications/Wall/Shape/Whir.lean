module

public import OAI.NumberTheory.Langlands.AG.RatFin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate
public import OAI.NumberTheory.Langlands.AG.Cup.Stage

/-! Good locus for wing numbers, and their basic rules. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l] {X Y : Space R.k}

structure Whir (S : Shape R) (f : X ⟶ S.atlas l) : Prop where
  charted : Charted X
  iso (x) : IsolatedAt (f ≫ wing (f.app x)) (spot x)

variable {f : X ⟶ S.atlas l}

section
variable [ChartDimAPI R.k]

lemma Whir.fin (w : S.Whir f) : RatFin f :=
  .of_isoAt w.charted (fun x => (w.iso x).of_comp)

lemma Whir.back (w : S.Whir f) (hy : Charted Y) {u : Y ⟶ X} (h : RatFin u) :
    S.Whir (u ≫ f) where
  charted := hy
  iso y := by
    rw [Category.assoc]
    exact (h.isolated hy w.charted y).comp (by rw [spot_comp]; exact w.iso _)

lemma Whir.chart (w : S.Whir f) {u : Y ⟶ X} (h : PQPChart u) :
    S.Whir (u ≫ f) :=
  w.back h.charted (.of_etale h.charted w.charted h.etale)

lemma Whir.mini (w : S.Whir f) (hy : Charted Y) {u : Y ⟶ X} (h : MiniEtale u) :
    S.Whir (u ≫ f) :=
  w.back hy (.of_mini hy w.charted h)

end

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

structure WhirLaw (S : Shape R) (l : ℕ) [NeZero l] : Prop where
  cart {X : Space R.k} {f : X ⟶ S.atlas l} (hx : Charted X) (hd : DimLE X (S.overhead l))
    {G : GD X} {F : G.Map (S.gd l) f} :
    Cup.Cart F → S.Whir f
  chart {X U : Space R.k} {f : X ⟶ S.atlas l} (w : S.Whir f)
    {u : U ⟶ X} (hu : PQPChart u) (z : ECy X (S.overhead l)) (y) :
    S.wingNumber f z (u.app y) =
      localDegree ((u ≫ f) ≫ wing (f.app (u.app y))) (spot y)
        (ECy.eval u z) ((R.meadowOp _).eval (ptClass _))
  lin {X : Space R.k} {f : X ⟶ S.atlas l} (w : S.Whir f) (x) :
    ∃ L : ECy X (S.overhead l) →ₗ[ℚ] ℚ, ∀ z, L z = S.wingNumber f z x
  push {X Y : Space R.k} {f : X ⟶ S.atlas l} (w : S.Whir f)
    {u : Y ⟶ X} (hu : PQPProper u) (h : S.Whir (u ≫ f))
    (z : ECy Y (S.overhead l)) (x) :
    S.wingNumber f (ECy.push u z) x =
      ∑ᶠ y : Rf u x, S.wingNumber (u ≫ f) z y
  pull {X Y : Space R.k} {f : X ⟶ S.atlas l} (w : S.Whir f) (hy : Charted Y)
    {u : Y ⟶ X} (hu : MiniEtale u)
    (z : ECy X (S.overhead l)) (y) :
    S.wingNumber (u ≫ f) (ECy.pull u z) y = S.wingNumber f z (u.app y)

class WhirAPI (S : Shape R) : Prop where
  law (l : ℕ) [NeZero l] : WhirLaw S l

lemma whirLaw (S : Shape R) [WhirAPI S] (l : ℕ) [NeZero l] : WhirLaw S l :=
  WhirAPI.law l

namespace Whir

variable [WhirAPI S]

def linear (w : S.Whir f) (x : X (baseAlg R.k)) : ECy X (S.overhead l) →ₗ[ℚ] ℚ :=
  ((S.whirLaw l).lin w x).choose

lemma linear_apply (w : S.Whir f) (x) (z) : w.linear x z = S.wingNumber f z x :=
  ((S.whirLaw l).lin w x).choose_spec z

end Whir
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
