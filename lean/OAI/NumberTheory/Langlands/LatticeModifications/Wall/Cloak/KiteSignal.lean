module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak.Daylight
public import OAI.NumberTheory.Langlands.AG.Canopy

/-! # A signaling scheme on the special fiber -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space QC Wing
variable {R : Roster} {S : Shape R} {T : Trait S} {n : ℕ+} {l : ℕ}
    {ι : Type} [Finite ι]

namespace Cloak

variable {M : Model (Layer.plain S l) T}

abbrev coverCharge (B : Cloak M n) := B.e.pull M.gdSp

variable {B : Cloak M n}

structure Display (I : B.Hinge) (c : (mast (S.atlas l) ι).Sec) where
  d : Canopy B.coverCharge (Option ι)
  paid : ∀ ⦃A⦄ (y : M.special.space A), d.east.app y (B.coverCharge.ticket.eval y) =
    c.eval (M.special.base.app y)
  strict : ∀ ⦃A⦄ (y : B.S.space A) u, d.north.app (B.s.app y) u = 0
  sample : ∀ {K : Type} [Field K] [Algebra R.k K] [PerfectRing K R.p]
    (x : S.atlas l (CommAlgCat.of R.k K)), c.eval x = 0 → ∀ w : ι → K,
      ∃ y u, B.S.map.app y = x ∧ d.east.app (B.s.app y) u = w
  base : I.p ≫ I.c = B.Q.map
  zero (A : R.Alg) [PerfectRing A R.p] (y : I.C A) : c.eval (I.c.app y) = 0
  center (A : R.Alg) [PerfectRing A R.p] (x : S.atlas l A) :
    c.eval x = 0 → ∃! y, I.c.app y = x
  spokes (A : R.Alg) [PerfectRing A R.p] (x : I.C A)
    (w : Subline A (Option ι → A)) :
    ∃! y : B.Q.space A, I.p.app y = x ∧ d.coords.spur (B.q.app y) = w


structure Signal (I : B.Hinge) (c : (mast (S.atlas l) ι).Sec) extends Display I c where
  north : ∀ ⦃A⦄ {x y : M.special.space A} {a} (e : M.special.gd.Edge a x y) u,
    d.north.app y (B.coverCharge.beam.act e u) = d.north.app x u
  shift : ∀ ⦃A⦄ {x y z t : M.special.space A} {a b}
      (e : M.special.gd.Edge a x y) (e' : M.special.gd.Edge b z t),
    M.special.baseMap.arr.app a = M.special.baseMap.arr.app b →
    ∀ u w, d.east.app x u = d.east.app z w →
      d.east.app y (B.coverCharge.beam.act e u) = d.east.app t (B.coverCharge.beam.act e' w)

lemma afterglow_strict (B : Cloak M n) (x : B.S.space.Pt) :
    ptMap B.s x ∈ B.coverCharge.afterglow := by
  have h : Dense (ptMap B.s ⁻¹' B.coverCharge.suppᶜ) := by
    rw [Set.preimage_compl,← EStamp.pull_supp B.s_equivariant.map]
    exact B.strict
  exact closure_minimal (Set.preimage_mono subset_closure)
    (isClosed_closure.preimage (continuous_ptMap B.s)) (h x)


def Signal.dart {I : B.Hinge} {c : (mast (S.atlas l) ι).Sec} (z : Signal I c)
    (ho : IsOpenMap (ptMap M.special.gd.src)) :
    Dart R.p M.special.baseMap B.coverCharge c where
  v := z.d.east
  paid := z.paid
  src := ho
  edges _ x a e := by
    have e' : a.src = M.special.base.app x := e
    refine ⟨⟨x,a.actor,?_⟩,rfl,Reframe.Arrow.ext e'.symm (Shape.Actor.lower_refl _)⟩
    rw [← M.special.equivariant_base.inputs,← e']
    exact a.fits
  sample x hx w := by
    obtain ⟨y,u,e,h⟩ := z.sample x hx w
    have g := B.afterglow_strict (point y ⊥)
    rw [ptMap_point] at g
    rw [← B.s_base] at e
    exact ⟨_,_,e,g,h⟩
  shift := z.shift

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak
