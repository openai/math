module

public import OAI.NumberTheory.Langlands.OC.Composite.Tablet.Tablets
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.OC.BudgetBasic
import OAI.NumberTheory.Langlands.OC.Mat.BudgetMap

/-!
# Laws of the passed arrows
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
variable {d : ∀ i, Data (s i) (R i)}

namespace Tablet

variable {p} {A B C D : S.Bundle} {F E : LField}
variable {X Y Z T : Space (Scale.sigma U s)}
variable (x : Tablet p d X A) (y : Tablet p d Y B)
variable (z : Tablet p d Z C) (w : Tablet p d T D)
variable [Arith.PairTwistAPI] (e : Exhausts U d)
include e

theorem limit_eq {M : Mat X Y F} (hm : M.Admissible)
    {a : ∀ i, Mor (x.source i).gen (y.source i).gen}
    (h : ∀ᶠ i in U.f, x.arrow y M i = a i) {f}
    (k : x.bridge.GenMor y.bridge a f) :
    x.limit y M = f :=
  (((x.genMor y e hm).congr h).unique k)

theorem limit_budget {M : Mat X Y F} {m} (hm : M.Budget m) :
    A.Budget B (x.limit y M) (twist p e m) := by
  obtain ⟨f,h,k⟩ := x.budget y e hm
  rw [(x.genMor y e hm.admissible).unique h]
  exact k

theorem limit_congr {M N : Mat X Y F} (hm : M.Admissible)
    (h : ∀ᶠ k in (Scale.sigma U s).U, M k = N k) :
    x.limit y M = x.limit y N :=
  x.limit_eq y e hm (x.congr y e hm h) (x.genMor y e (hm.congr h))

theorem limit_id :
    x.limit (F := F) x (.id _) = aid _ :=
  x.limit_eq x e (Mat.budget_id ..).admissible (x.id e) x.bridge.GenMor_aid

theorem limit_add {M N : Mat X Y F} (hm : M.Admissible) (hn : N.Admissible) :
    x.limit y (M+N) = x.limit y M + x.limit y N :=
  x.limit_eq y e (hm.add hn) (x.add y e hm hn)
    ((x.genMor y e hm).add (x.genMor y e hn))

theorem limit_seq {M : Mat X Y F} {N : Mat Y Z F}
    (hm : M.Admissible) (hn : N.Admissible) :
    x.limit z (M.seq N) = x.limit y M ≫ₐ y.limit z N :=
  x.limit_eq z e (hm.seq hn) (x.seq y z e hm hn)
    ((x.genMor y e hm).seq (y.genMor z e hn))

theorem limit_tensor {M : Mat X Y F} {N : Mat Z T F}
    (hm : M.Admissible) (hn : N.Admissible) :
    (x.pair z).limit (y.pair w) (M.tensor N) = x.limit y M ⊗ₐ z.limit w N :=
  (x.pair z).limit_eq (y.pair w) e (hm.tensor hn) (x.tensor y z w e hm hn)
    ((x.genMor y e hm).tMap (z.genMor w e hn))

theorem limit_incl (le : F ≤ E) {M : Mat X Y F} (hm : M.Admissible) :
    x.limit y (M.map (LField.incl le)) = x.limit y M :=
  x.limit_eq y e (hm.map _) (x.incl y e le hm) (x.genMor y e hm)

theorem limit_braid :
    (x.pair y).limit (F := F) (y.pair x) (.braid _ _) = (tBraid A.gen B.gen).hom :=
  (x.pair y).limit_eq (y.pair x) e (Mat.budget_braid ..).admissible
    (x.braid y e) (x.bridge.GenMor_tBraid y.bridge)

theorem limit_assoc :
    ((x.pair y).pair z).limit (F := F) (x.pair (y.pair z)) (.assoc _ _ _) =
      (tAssoc A.gen B.gen C.gen).hom :=
  ((x.pair y).pair z).limit_eq (x.pair (y.pair z)) e (Mat.budget_assoc ..).admissible
    (x.assoc y z e) (x.bridge.GenMor_tAssoc y.bridge z.bridge)

theorem limit_lUnit :
    ((one p d).pair x).limit (F := F) x (.lUnit _) = (tLUnit A.gen).hom :=
  ((one p d).pair x).limit_eq x e (Mat.budget_lUnit ..).admissible
    (x.lUnit e) x.bridge.GenMor_tLUnit

theorem limit_rUnit :
    (x.pair (one p d)).limit (F := F) x (.rUnit _) = (tRUnit A.gen).hom :=
  (x.pair (one p d)).limit_eq x e (Mat.budget_rUnit ..).admissible
    (x.rUnit e) x.bridge.GenMor_tRUnit
