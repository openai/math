module

public import OAI.NumberTheory.Langlands.AG.Cup.Port
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Cadastre
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill

/-!
# A degree by Cartier cuts

Here we define a recipe to compute intersection numbers on the vertical
cycle. It works directly with top-dimensional cycles and reduces by
successive Cartier cuts to a calibrated multiplicity for an orbit,
marked at a single chosen point.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space MeasureTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R} {D : Setting R} {O : Layer S} {X : Space R.k}

/-- Reduced closed images in screen and atlas (framed) respectively.
Used at the bottom step (a framed point). -/
structure Display (f : X ⟶ O.sp) where
  A : Space R.k
  B : Space R.k
  raw : A ⟶ S.atlas O.level
  sp : B ⟶ O.sp
  toRaw : B ⟶ A
  proj : X ⟶ B
  closedRaw : ClosedImm raw
  closedSp : ClosedImm sp
  redRaw : Reduced A
  redSp : Reduced B
  rangeRaw : Set.range (ptMap raw) = closure (Set.range (ptMap (f ≫ O.spBase)))
  rangeSp : Set.range (ptMap sp) = closure (Set.range (ptMap f))
  sq : sp ≫ O.spBase = toRaw ≫ raw
  fac : proj ≫ sp = f

variable (C : Cadastre S) (r : Reading D O) (ν : D.Trace)

/-- Label event that this piece is selected at b. -/
def Display.event {f : X ⟶ O.sp} (t : Display f) (b : Badge S (baseAlg R.k)) : Set D.Stone :=
  {d | ∃ x, t.sp.app x = r.lands b d}

/-- Rules for calibrated intersection. Arguments:

* abstract frame calibration criterion C;
* label reading r and averaging trace ν;
* framed stage (X,H,f); cycle z of (top) dimension n on X;
* list ls of n − (frame overhead) real line classes;
* result.

Closed substages in `restrict` and `cut` are taken equivariantly
(the map F must give the pullback groupoid there).
-/
inductive Computes :
    {X : Space R.k} → {n : ℤ} → (H : GD X) → (X ⟶ O.sp) →
    ECy X n → List H.lineR → ℝ → Prop
  | point {X : Space R.k} {H : GD X} {f : X ⟶ O.sp} (hi : IrreducibleSpace X.Pt)
      (t : Display f)
      (b : Badge S (baseAlg R.k)) (x : t.A (baseAlg R.k)) (hb : b.low O.level = t.raw.app x)
      (c : ECy t.A (S.overhead O.level)) (hc : C t.raw b c)
      {z : ECy X (S.overhead O.level)} (q : ℚ) (he : ECy.push t.proj z = q • ECy.pull t.toRaw c) :
      Computes H f z [] (q * ν.amount (t.event r b) / R.Haar.real b.stabilizer)

  | zero {X : Space R.k} {n : ℤ} {H : GD X} {f : X ⟶ O.sp} {ls : List H.lineR} :
      Computes H f (0 : ECy X n) ls 0
  | add {X : Space R.k} {n : ℤ} {H : GD X} {f : X ⟶ O.sp}
      {z z' : ECy X n} {ls : List H.lineR} {u v : ℝ}
      (a : Computes H f z ls u) (b : Computes H f z' ls v) :
      Computes H f (z+z') ls (u+v)
  | smul {X : Space R.k} {n : ℤ} {H : GD X} {f : X ⟶ O.sp}
      {z : ECy X n} {ls : List H.lineR} {u : ℝ}
      (a : Computes H f z ls u) (q : ℚ) :
      Computes H f (q • z) ls (q • u)

  | perm {X : Space R.k} {n : ℤ} {H : GD X} {f : X ⟶ O.sp}
      {z : ECy X n} {ls ls' : List H.lineR} {u : ℝ}
      (a : Computes H f z ls u) (e : ls.Perm ls') :
      Computes H f z ls' u
  | headZero {X : Space R.k} {n : ℤ} {H : GD X} {f : X ⟶ O.sp}
      {z : ECy X n} {ls : List H.lineR} :
      Computes H f z (0 :: ls) 0
  | linear {X : Space R.k} {n : ℤ} {H : GD X} {f : X ⟶ O.sp}
      {z : ECy X n} {L M : H.lineR} {ls : List H.lineR} {u v : ℝ}
      (a : Computes H f z (L :: ls) u) (b : Computes H f z (M :: ls) v) (s : ℝ) :
      Computes H f z ((L+s • M) :: ls) (u+s*v)

  | restrict {X Y : Space R.k} {n : ℤ} {H : GD X} {I : GD Y} {f : X ⟶ O.sp}
      (j : Y ⟶ X) (F : I.Map H j) (hj : ClosedImm j) (hF : Cup.Cart F)
      (hy : Charted Y) (hd : DimLE Y n)
      {z : ECy Y n} {ls : List H.lineR} {u : ℝ}
      (port : ∀ x ∈ ls, x ∈ Cup.port H)
      (a : Computes I (j ≫ f) z (ls.map (GD.linePull F)) u) :
      Computes H f (ECy.push j z) ls u
  | cut {X Y : Space R.k} {m n : ℤ} {H : GD X} {I : GD Y} {f : X ⟶ O.sp}
      (j : Y ⟶ X) (F : I.Map H j) (hj : ClosedImm j) (hF : Cup.Cart F)
      (hy : Charted Y) (hd : DimLE Y n) (hn : m = n+1)
      (d : Cup.Stroke H) (hs : d.zeros ⊆ Set.range (ptMap j))
      {z : ECy X m} {ls : List H.lineR} {u : ℝ}
      (port : ∀ x ∈ d.cl :: ls, x ∈ Cup.port H)
      (a : Computes I (j ≫ f) (ECy.cap (eulerAt d.s j) n z) (ls.map (GD.linePull F)) u) :
      Computes H f z (d.cl :: ls) u

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
