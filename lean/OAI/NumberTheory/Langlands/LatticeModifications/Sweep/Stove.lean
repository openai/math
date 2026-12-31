module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Bulb.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Bulb.BulbFlash

/-!
# The stove: performance with assays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe
open scoped Ac
variable {X : Dial} {A W : Ac.{0}} [Tensor A]
    (S : Performance X.C A) (T : ActionA W A)

structure Stove (d : ℕ) where
  s : Sonar d X
  H : AF s.C.triCat.ac W
  move (x : ℚ) : S.action.ModData T (Bulb.receipt H x)

variable {T} {d : ℕ}

/-- A presentation of the source in the performance. -/
structure Fuel (F : Enh X.C X.C) where
  sat : A
  i : S.actor sat ≅ F

variable {S} (p : Stove S T d) {F G : Enh X.C X.C}

namespace Stove

abbrev assay (x : ℚ) : AF X.C.triCat.ac W :=
  Bulb.receipt p.H x

def pure (x : ℚ) (v : X.C.Obj) : Prop :=
  p.s.base.P.Icc 0 0 ((p.s.listenAt x).obj v)

abbrev ray (f : Fuel S F) (α : F ⟶ G) (x : ℚ) (v : X.C.triCat.ac) :
    Mor (T (p.assay x v) f.sat) (p.assay x (X.C.triCat.pack (G.ob v))) :=
  ((p.move x).move v f.sat).hom ≫ₐ
    (p.assay x).map (X.C.triCat.packMor (atV (f.i.hom ≫ α) v))

variable [Abel W]

abbrev kernel (f : Fuel S F) (α : F ⟶ G) (x : ℚ) (v : X.C.triCat.ac) :=
  (p.ray f α x v).ker


/-- Short homes from admissible full homes and slits. -/
def Admit (x : ℚ) (R : (v : X.C.triCat.ac) → Sb (p.assay x v) → Prop)
    (v : X.C.Obj) : Prop :=
  ∃ (w : X.C.triCat.ac) (i : Mor (X.C.triCat.pack v) w),
    Sill (C := X.C.triCat) v w ∧ ((p.assay x).map i).Monic ∧
    R w ((p.assay x).map i).range

variable [Measured W]

def Test (r : ℝ) (n : A → ℝ) (α : F ⟶ G) (ε y : ℝ)
    (home : Set X.C.Obj) : Prop :=
  ∃ (f : Fuel S F) (b : Bulb f.sat), n b.lamp = 1 ∧ n b.dress = r ∧
  ∀ x : ℚ, y ≤ x → ∀ v ∈ home,
    p.Admit x (fun w J => p.pure x w ∧ p.pure x (G.ob w) ∧
      b.Flame T (ε/2) J (p.kernel f α x w)) v

structure Valid [PricingAPI] (n : A → ℝ) : Prop where
  price : p.s.TruePrice
  zeroth : p.s.base.P.Zeroth p.H
  exact (a : A) : (T.right a).Exact
  actor (a) : 0 < n a → X.Shows X (DMap.mk (S.actor a)) (n a)
  pure (x a v) : p.pure x v → p.pure x ((S.actor a).ob v)

end Stove
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
