module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

/-!
# Gallery deals

The `auction` is the deal defined by lens wire aperture recipe-kernels, quoted at
the given rates (evaluated at sum width and separate yaw fees). This is raw data:
terms and credibility/lifting to be established under conditions later.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}

variable [Serre.Available.{0}] [Db.Law]
  {F G : Face}
  {O : Objective (f.years I) U F m} {P : Objective (f.years I) U G m}
  {a : O.Scope} {b : P.Scope}

namespace Focus

variable (g : Focus O)

abbrev slate (x : O.Seed) (p : O.Token) (h : O.fol.roll.live x p) : Slate f U m :=
  ⟨O.fol.box x p, g.l.bound x p h⟩

abbrev rootSlate (i : a.Eye) : Slate f U m :=
  g.slate O.root i.p i.live

end Focus

variable {g : Focus O} {h : Focus P}

abbrev Lens.photo (l : Lens g) (p : O.Token) (h : O.fol.roll.live O.root p) : Photo f U m :=
  ⟨g.slate _ _ h, O.w p, _, (l.cells p h).ι, (l.cells p h).mono⟩

abbrev Lens.shot (l : Lens g) (i : a.Eye) : Photo f U m :=
  l.photo i.p i.live

variable {Z : Type} {e : Spool f U}

@[instance_reducible]
def auction (r : Recipe U (f.lamp m) Z) (rate : Qty → O.D → P.D → Z → ℝ)
    (x : Mount e g) (l : Lens g) (v : a.Open) (y : Mount e h) (n : Lens h) (w : b.Open) :
    Deal (x.hall l v) (y.hall n w) Z where
  ker (i : a.Eye) (j : b.Eye) := (l.shot i).kernel (n.shot j) r
  mass (i : a.Eye) (j : b.Eye) := rate (i.w + j.w) i.fee j.fee

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
