module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Pose
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Face

/-! Album of chosen receipt isomorphisms at witnesses. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}
    {D : Gleaner x U m}

attribute [local irreducible] DMap.h Mint.up DGCat.instCategoryObj

lemma have_pose (good : D.Good 1) (d : Draw x U F m D)
    {r : Recipe U (x.lamp m) M} {Ω : M} {R : Row M (scanVal x U F m)} {v}
    {a : R.src ≅ (gen x U F m).obj v} {p ℓ b f}
    (earn : Earns x U m F r Ω R v a.hom p ℓ b f) :
    ∃ i : R.map (see x U F m D p) ≅ (due x U m r Ω ℓ b).map D.up,
      Pose d a f (Row.srcIso i) := by
  obtain ⟨l,e⟩ := earn
  obtain ⟨i,g⟩ := e D good d
  exact ⟨i,l,g.trans (Category.assoc ..).symm⟩

set_option backward.isDefEq.respectTransparency.types false in
structure Album (t : Trolley h M) (D : Gleaner x U m) where
  lit : Lit t D
  dx : Draw h.ex U F m D
  dy : Draw h.ey U G m D

def Lit.album (l : Lit t D) : Album t D := ⟨l,l.drawX.some,l.drawY.some⟩

namespace Album
variable (A : Album t D)

attribute [local irreducible] Pose Earns

def left {q : Tint t} {v r} (i : LX q v r) {p} (hp : t.HotX v p) :
    r.map (seeX h D p) ≅ (jointClaim t ⟨v,p,hp⟩ q).map D.up :=
  (have_pose (x := h.ex) (R := r) A.lit.mint A.dx (a := i.iso) (i.earns p hp)).choose

lemma left_pose {q : Tint t} {v r} (i : LX q v r) {p} (hp : t.HotX v p) :
    Pose A.dx i.iso (p := p) (t.cubeX v p q.val) (Row.srcIso (A.left i hp)) :=
  (have_pose (x := h.ex) (R := r) A.lit.mint A.dx (a := i.iso) (i.earns p hp)).choose_spec

def right {a : Gilt t} {r} (i : LY a r) (q : Tint t) :
    r.map (seeY h D q.val) ≅ (jointClaim t a q).map D.up :=
  (have_pose (x := h.ey) (R := r) A.lit.mint A.dy (a := i.iso) (i.earns q.val q.2)).choose

lemma right_pose {a : Gilt t} {r} (i : LY a r) (q : Tint t) :
    Pose A.dy i.iso (p := q.val) (t.cubeY a.s a.x q.val) (Row.srcIso (A.right i q)) :=
  (have_pose (x := h.ey) (R := r) A.lit.mint A.dy (a := i.iso) (i.earns q.val q.2)).choose_spec

end Album

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
