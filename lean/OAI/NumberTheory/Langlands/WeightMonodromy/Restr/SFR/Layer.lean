module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Grain

/-!
Before averaging: enrich a restriction diagram with grains.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {C : Ac} [Abel C] {V A G : Type}

structure Layer (D : Diagram C V (Option A) G) (Y : Type) where
  g (v : V) (x : Option A → ℝ) : Grain Y ((D.loc v).slab x)

namespace Layer

variable {D : Diagram C V (Option A) G} {Y : Type} (F : Layer D Y)

def joint (x : Option A → ℝ) (a : V → ℝ)
    {ι : Type} [Fintype ι] (v : ι → V) (w : ι → ℝ) (J : ι → Band Y) (t : ι → ℝ) :
    Sb (D.box x a) :=
  Finset.univ.sup fun i =>
    (D.read (v i) x a (a (v i)) (a (v i) + t i)).push
      (F.g (v i) x (w i) (J i) _ _)

variable [Measured C]

def rank (x : Option A → ℝ) (a : V → ℝ)
    {ι : Type} [Fintype ι] (v : ι → V) (w : ι → ℝ) (J : ι → Band Y) (t : ι → ℝ) : ℝ :=
  (len C).sb (F.joint x a v w J t)

structure Law [Fintype V] [Fintype A] (W : World V (Option A) G)
    (s : V → Site A Y) (rd c : ℝ) : Prop where
  valid : D.Valid W
  same (v) : (s v).n = W.n v
  reg (v) : (s v).Regular
  grain (v) {x} (hx : 0 ≤ width x) : (F.g v x).Law (s v) (width x)
  step (v) {x y} (hyx : y ≤ x) (hy : 0 ≤ width y) :
    (F.g v x).Step (F.g v y) (s v) (x-y) ((D.loc v).shrink x y)
  translate {x} (hx : 0 ≤ width x) {a b} (hab : degree s a = degree s b)
      {ι : Type} [Fintype ι] (v : ι → V) (w : ι → ℝ) (J : ι → Band Y) (t : ι → ℝ)
      (hw : 0 ≤ w) (hJ : ∀ i, (s (v i)).Fits (J i)) (ht : 0 ≤ t) :
    F.rank x a v w J t = F.rank x b v w J t
  bound {x} (hx : 0 ≤ width x) {a} (hd : 0 ≤ degree s a)
      {t} (ht : 0 ≤ t) {w} (hw : 0 < w)
      {J : Band Y} {S M} (hJ : Narrow J S M) :
    let d := degree s a
    F.rank x a id (fun _ => w) (fun _ => J) t ≤
      width x * cost w J + d * mass w J + error c (width x) d (total s t) w S rd M

end Layer
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
