module

public import OAI.NumberTheory.Langlands.OC.Composite.CompositeTwist
import OAI.NumberTheory.Langlands.OC.BudgetBasic

/-!
Wire-stage comparison data through an arithmetic passage.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace Composite

variable {I : Type} {U : UFrame I} {s : I → Scale}
variable {R : I → Arith} {S : Arith} (p : Arith.Passage U R S)
variable (d : ∀ i, Data (s i) (R i))
variable {X Y Z T : Space (Scale.sigma U s)} {F E : LField}

/-- How the bundles and slice bases match up on a wire. This bookkeeping
can equally name any arbitrary stage. -/
structure Tablet (X : Space (Scale.sigma U s)) (A : S.Bundle) where
  slice : X.Slice
  source (i : I) : (R i).Bundle
  stage (i : I) : (d i).Stage (slice.space i) (source i)
  bridge : Arith.Bridge p source A

namespace Tablet

abbrev one : Tablet p d (.unit (Scale.sigma U s)) S.unit :=
  ⟨.unit, fun i => (R i).unit, fun i => .one (d i), p.unit⟩

variable {p d} {A B C D : S.Bundle}
variable (x : Tablet p d X A) (y : Tablet p d Y B)
variable (z : Tablet p d Z C) (w : Tablet p d T D)

abbrev pair : Tablet p d (X.tensor Y) (A.tensor B) :=
  ⟨x.slice.tensor y.slice, fun i => (x.source i).tensor (y.source i),
    fun i => (x.stage i).pair (y.stage i), x.bridge.tensor y.bridge⟩

@[expose]
def arrow (M : Mat X Y F) (i : I) :=
  (x.stage i).map (y.stage i) (x.slice.matrix y.slice M i)

variable (e : Exhausts U d)
include e

theorem congr {M N : Mat X Y F} (hm : M.Admissible)
    (h : ∀ᶠ k in ((Scale.sigma U s)).U, M k = N k) :
    ∀ᶠ i in U.f, x.arrow y M i = x.arrow y N i := by
  filter_upwards [e.good F, x.slice.admissible y.slice hm, x.slice.congr y.slice h]
    with i hi hm' he
  exact (x.stage i).congr (y.stage i) hi hm' he

theorem id :
    ∀ᶠ i in U.f, x.arrow (F := F) x (.id _) i = aid _ := by
  filter_upwards [e.good F] with i hi
  rw [arrow, x.slice.id]
  exact (x.stage i).id hi

theorem add {M N : Mat X Y F} (hm : M.Admissible) (hn : N.Admissible) :
    ∀ᶠ i in U.f, x.arrow y (M+N) i = x.arrow y M i + x.arrow y N i := by
  filter_upwards [e.good F, x.slice.admissible y.slice hm, x.slice.admissible y.slice hn]
    with i hi hm' hn'
  exact (x.stage i).add (y.stage i) hi hm' hn'

theorem seq {M : Mat X Y F} {N : Mat Y Z F}
    (hm : M.Admissible) (hn : N.Admissible) :
    ∀ᶠ i in U.f, x.arrow z (M.seq N) i = x.arrow y M i ≫ₐ y.arrow z N i := by
  filter_upwards [e.good F, x.slice.admissible y.slice hm, y.slice.admissible z.slice hn,
    x.slice.admissible z.slice (hm.seq hn), x.slice.seq y.slice z.slice M N]
    with i hi hm' hn' g he
  exact ((x.stage i).congr (z.stage i) hi g he).trans
    ((x.stage i).seq (y.stage i) (z.stage i) hi hm' hn')

theorem tensor {M : Mat X Y F} {N : Mat Z T F}
    (hm : M.Admissible) (hn : N.Admissible) :
    ∀ᶠ i in U.f, (x.pair z).arrow (y.pair w) (M.tensor N) i =
      x.arrow y M i ⊗ₐ z.arrow w N i := by
  filter_upwards [e.good F, x.slice.admissible y.slice hm, z.slice.admissible w.slice hn]
    with i hi hm' hn'
  exact (x.stage i).tensor (y.stage i) (z.stage i) (w.stage i) hi hm' hn'

theorem incl (le : F ≤ E) {M : Mat X Y F} (hm : M.Admissible) :
    ∀ᶠ i in U.f, x.arrow y (M.map (LField.incl le)) i = x.arrow y M i := by
  filter_upwards [e.compatible le, x.slice.admissible y.slice hm] with i hi hm'
  exact (x.stage i).incl_of (y.stage i) hi hm'

theorem braid :
    ∀ᶠ i in U.f, (x.pair y).arrow (F := F) (y.pair x) (.braid _ _) i =
      (tBraid (x.source i).gen (y.source i).gen).hom := by
  filter_upwards [e.good F] with i hi
  simp only [arrow, pair, Space.Slice.braid]
  exact (x.stage i).braid (y.stage i) hi

theorem assoc :
    ∀ᶠ i in U.f, ((x.pair y).pair z).arrow (F := F) (x.pair (y.pair z)) (.assoc _ _ _) i =
      (tAssoc (x.source i).gen (y.source i).gen (z.source i).gen).hom := by
  filter_upwards [e.good F] with i hi
  simp only [arrow, pair, Space.Slice.assoc]
  exact (x.stage i).assoc (y.stage i) (z.stage i) hi

theorem lUnit :
    ∀ᶠ i in U.f, ((one p d).pair x).arrow (F := F) x (.lUnit _) i =
      (tLUnit (x.source i).gen).hom := by
  filter_upwards [e.good F] with i hi
  simp only [arrow, pair, one, Space.Slice.lUnit]
  exact (x.stage i).lUnit hi

theorem rUnit :
    ∀ᶠ i in U.f, (x.pair (.one p d)).arrow (F := F) x (.rUnit _) i =
      (tRUnit (x.source i).gen).hom := by
  filter_upwards [e.good F] with i hi
  simp only [arrow, pair, one, Space.Slice.rUnit]
  exact (x.stage i).rUnit hi

open Classical in
/-- The generic arrow through the passage (or zero if not available).
This assignment is independent of `Exhausts`. -/
def limit (M : Mat X Y F) : Mor A.gen B.gen :=
  if h : ∃ f, x.bridge.GenMor y.bridge (x.arrow y M) f then h.choose else 0

variable [Arith.PairTwistAPI]

theorem budget {M : Mat X Y F} {m} (hm : M.Budget m) :
    ∃ f, x.bridge.GenMor y.bridge (x.arrow y M) f ∧ A.Budget B f (twist p e m) := by
  obtain ⟨_, hs, hg⟩ := x.slice.budget y.slice hm
  apply (twist_pair p e hs).budget
  filter_upwards [e.good F, hg] with i hi h
  exact (x.stage i).budget (y.stage i) hi h

theorem genMor {M : Mat X Y F} (hm : M.Admissible) :
    x.bridge.GenMor y.bridge (x.arrow y M) (x.limit y M) := by
  obtain ⟨_, hf, -⟩ := x.budget y e hm.choose_spec
  rw [limit, dite_eq_left (show ∃ _, _ from ⟨_, hf⟩)]
  exact Exists.choose_spec _
