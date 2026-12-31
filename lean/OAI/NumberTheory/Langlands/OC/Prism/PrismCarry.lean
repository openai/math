module

public import OAI.NumberTheory.Langlands.OC.Prism
public import OAI.NumberTheory.Langlands.OC.Stages
public import OAI.NumberTheory.Langlands.OC.Reindex
import OAI.NumberTheory.Langlands.OC.RealizationRank
import OAI.NumberTheory.Langlands.OC.Space.SpaceRank

/-!
# Transport of ordinary coordinates through a prism

Given a prism (graded tensor map on bundles) and a corresponding
reindexing, transport ordinary coordinate data. For persistence
in Paper 1.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


variable {s t : Scale} {R S : Arith} {c : ℝ} (p : Prism R S c) (r : Reindex s t c)
  (d : Data s R)

namespace Prism

variable {F : LField}

abbrev atom (X : Space t) : S.Bundle := p.send X.grade (d.atom (r.space X))

structure Stage (X : Space t) (A : S.Bundle) where
  facet : p.Facet X.grade A
  stage : d.Stage (r.space X) facet.src

def stage (W : Wire t) : p.Stage r d W.space (W.bundle (p.atom r d)) :=
  W.decorate _ (p.Stage r d)
    ⟨.one p, .one d⟩
    (fun x y => ⟨x.facet.pair y.facet, x.stage.pair y.stage⟩)
    (fun X => ⟨.leaf p _ _, .mk (.leaf (r.space X))⟩)

def carry : Data t S where
  atom := p.atom r d
  map A B M := (p.stage r d A).facet.map (p.stage r d B).facet <|
    (p.stage r d A).stage.map (p.stage r d B).stage (r.matrix M)
  twist m := p.twist (d.twist (r.divisor m))

theorem carry_good (h : d.Good F) : (p.carry r d).Good F where
  neutral X := p.neutral _ _ (h.neutral _)
  rank_reg := by
    change (p.send 1 (d.atom (r.space (.reg t)))).rank = _
    rw [p.rank, h.atom_rank, r.rank, Space.rank_reg, one_mul]
    change c⁻¹ ^ 1 * c ^ 1 = 1
    rw [pow_one, pow_one, inv_mul_cancel₀ r.pos.ne']
  twistLaw :=
    { add := by intro m n; simp only [carry, r.divisor_add, h.twistLaw.add, p.twist_add]
      mono := fun _ _ e => p.mono (h.twistLaw.mono (r.mono e))
      deg := by
        intro m
        rw [carry]
        dsimp only
        rw [p.degree, h.twistLaw.deg, r.degree, mul_left_comm, mul_inv_cancel₀ r.pos.ne', mul_one]
      sup := by
        intro m n
        simp only [carry, r.divisor_sup]
        exact p.lub _ _ _ (h.twistLaw.sup _ _) }
  budget hm := Facet.budget _ _ hm.grade (Data.Stage.budget _ _ h (r.budget hm))
  congr {A B _ _} hm he := by
    let x := p.stage r d A
    let y := p.stage r d B
    exact congrArg (x.facet.map y.facet)
      (x.stage.congr y.stage h (r.admissible hm) (r.filter.eventually he))
  id A := by
    let x := p.stage r d A
    exact (congrArg (x.facet.map x.facet) (x.stage.id h)).trans x.facet.id
  add {A B _ _} hm hn := by
    let x := p.stage r d A
    let y := p.stage r d B
    exact (congrArg (x.facet.map y.facet)
      (x.stage.add y.stage h (r.admissible hm) (r.admissible hn))).trans (x.facet.add _ _ _)
  seq {A B C _ _} hm hn := by
    let x := p.stage r d A
    let y := p.stage r d B
    let z := p.stage r d C
    exact (congrArg (x.facet.map z.facet)
      (x.stage.seq y.stage z.stage h (r.admissible hm) (r.admissible hn))).trans
      (x.facet.seq y.facet z.facet hm.grade hn.grade _ _)
  tensor {A B C D _ _} hm hn := by
    let x := p.stage r d A
    let y := p.stage r d B
    let z := p.stage r d C
    let w := p.stage r d D
    exact (congrArg ((x.facet.pair z.facet).map (y.facet.pair w.facet))
      (x.stage.tensor y.stage z.stage w.stage h (r.admissible hm) (r.admissible hn))).trans
      (x.facet.tensor z.facet y.facet w.facet hm.grade hn.grade _ _)
  assoc A B C := by
    let x := p.stage r d A
    let y := p.stage r d B
    let z := p.stage r d C
    exact (congrArg (((x.facet.pair y.facet).pair z.facet).map
      (x.facet.pair (y.facet.pair z.facet))) (x.stage.assoc y.stage z.stage h)).trans
      (x.facet.assoc y.facet z.facet)
  braid A B := by
    let x := p.stage r d A
    let y := p.stage r d B
    exact (congrArg ((x.facet.pair y.facet).map (y.facet.pair x.facet))
      (x.stage.braid y.stage h)).trans (x.facet.braid y.facet)
  lUnit A := by
    let x := p.stage r d A
    exact (congrArg (((Facet.one p).pair x.facet).map x.facet) (x.stage.lUnit h)).trans
      x.facet.lUnit
  rUnit A := by
    let x := p.stage r d A
    exact (congrArg ((x.facet.pair (.one p)).map x.facet) (x.stage.rUnit h)).trans
      x.facet.rUnit

theorem carry_full (h : d.Full) : (p.carry r d).Full where
  good F := p.carry_good r d (h.good F)
  incl {_ _} le {A B _} hm := by
    let x := p.stage r d A
    let y := p.stage r d B
    exact congrArg (x.facet.map y.facet) (x.stage.incl y.stage h le (r.admissible hm))
  pull _ _ := by simp only [carry, r.divisor_pull, h.pull]

section

variable {A B : Base}

structure Matches (p : Prism A.R B.R c) : Prop where
  path (F : LField) (v : Place F) (a : ℝ) :
    p.twist ((A.place F v).twist (a / c)) = (B.place F v).twist a
  scalar x :
    p.scalar (A.R.unit.map _ (A.scalar x)) = B.R.unit.map _ (B.scalar x)

def realization (p : Prism A.R B.R c) (h : Matches p)
    (d : Realization s A) : Realization t B where
  toData := p.carry r d.toData
  full := p.carry_full r _ d.full
  path _ _ := by simp only [carry, r.divisor_single, d.path, h.path]
  scalar x := (congrArg p.scalar (d.scalar x)).trans (h.scalar _)

end

def same (R : Arith) : Prism R R 1 where
  send _ A := A
  map _ _ _ _ f := f
  neutral _ _ h := h
  rank _ _ := by simp
  id _ _ := rfl
  add _ _ _ _ _ _ := rfl
  seq _ _ _ _ _ _ _ := rfl
  unit := .refl _
  mul _ _ _ _ := .refl _
  fits_unit := .refl _
  fits_mul _ _ _ _ := .refl _
  tensor _ _ _ _ _ _ _ _ := by simp [IsoA.refl]
  assoc _ _ _ _ _ _ := by simp [IsoA.refl]
  braid _ _ _ _ := by simp [IsoA.refl]
  lUnit _ _ := by simp [IsoA.refl]
  rUnit _ _ := by simp [IsoA.refl]
  twist D := D
  twist_add _ _ := rfl
  mono := fun _ _ h => h
  degree _ := by simp
  lub _ _ _ h := h
  budget _ := fun h => h

theorem same_matches (A : Base) : Matches (A := A) (B := A) (same A.R) where
  path _ _ _ := by rw [div_one]; rfl
  scalar _ := by simp [scalar, same, IsoA.refl]

end Prism
end OAI.NumberTheory.Langlands.OC
