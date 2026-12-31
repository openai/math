module
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.CategoryTheory.Langlands.TensorBiadditivity
public import Mathlib.Basic.Real.Basic

/-!
# Coherent ribbons (abstract)

A `Ribbon C` is a strong symmetric monoidal functor from the discrete
monoidal category of real numbers under addition to `C`. Use
`OAI.NumberTheory.Langlands.Ribbon.Arith` for `Valid` on ribbons in `R.B`; these
are the families of invertible neutral bundles `I` from Paper 1,
reparametrized additively: here `I.obj e` has rank `exp (-e)`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C D : Ac}

/-- Identity (if the parameters match) or zero arrow. -/
def ribbonChange (obj : ℝ → C) (x y : ℝ) : Mor (obj x) (obj y) :=
  if h : x = y then by subst y; exact aid _ else 0

@[simp] theorem ribbonChange_self (obj : ℝ → C) (x : ℝ) : ribbonChange obj x x = aid _ := by
  simp [ribbonChange]

theorem ribbonChange_ne (obj : ℝ → C) {x y : ℝ} (h : x ≠ y) : ribbonChange obj x y = 0 :=
  dite_eq_right h

theorem ribbonChange_map (obj : ℝ → C) (F : AF C D) (x y : ℝ) :
    ribbonChange (fun z => F (obj z)) x y = F.map (ribbonChange obj x y) := by
  by_cases h : x = y
  · subst y; simp
  · simp [ribbonChange_ne _ h]

/-- Strong symmetric monoidal family indexed by ℝ. -/
structure Ribbon (C : Ac) [Tensor C] where
  obj : ℝ → C
  mul (x y : ℝ) : IsoA (obj x ⊗ₒ obj y) (obj (x + y))
  unit : IsoA (tUnit C) (obj 0)
  /-- Identity (if x = y) or zero arrow. A field to allow preservation by
  `push` on the nose, even off-diagonal. Use `ribbonChange` as default. -/
  change (x y : ℝ) : Mor (obj x) (obj y)
  change_self (x : ℝ) : change x x = aid _
  change_ne {x y : ℝ} (h : x ≠ y) : change x y = 0
  assoc (x y z : ℝ) :
    (mul x y).hom ▷ₐ obj z ≫ₐ (mul _ _).hom ≫ₐ change _ _ =
    (tAssoc _ _ _).hom ≫ₐ obj x ◁ₐ (mul y z).hom ≫ₐ (mul _ _).hom
  braid (x y : ℝ) :
    (mul x y).hom ≫ₐ change _ _ = (tBraid _ _).hom ≫ₐ (mul y x).hom
  lunit (x : ℝ) :
    unit.hom ▷ₐ obj x ≫ₐ (mul _ _).hom ≫ₐ change _ _ = (tLUnit (obj x)).hom
  runit (x : ℝ) :
    obj x ◁ₐ unit.hom ≫ₐ (mul _ _).hom ≫ₐ change _ _ = (tRUnit (obj x)).hom

namespace Ribbon
variable [Tensor C] [Tensor D]

attribute [simp] change_self

/-- Push ribbons through a tensor functor. -/
@[instance_reducible] def push (I : Ribbon C) (G : TFun C D) : Ribbon D where
  obj x := G (I.obj x)
  mul x y := (G.mul _ _).trans (G.iso (I.mul x y))
  unit := G.unit.trans (G.iso I.unit)
  change x y := G.map (I.change x y)
  change_self _ := by rw [I.change_self, G.map_aid]
  change_ne h := by rw [I.change_ne h, G.map_zero]
  assoc x y z := by
    simp only [IsoA.trans, AF.iso, wr_seq, wl_seq, Mor.seq_assoc]
    rw [raₐ% G.mul_nat_right, raₐ% G.mul_nat_left]
    simp only [← G.map_seq]
    rw [I.assoc, G.map_seq, raₐ% G.assoc]
  braid x y := by
    simp only [IsoA.trans, AF.iso, Mor.seq_assoc]
    rw [← G.map_seq, I.braid, G.map_seq, raₐ% G.braid]
  lunit x := by
    simp only [IsoA.trans, AF.iso, wr_seq, Mor.seq_assoc]
    rw [raₐ% G.mul_nat_right]
    simp only [← G.map_seq]
    rw [I.lunit, G.lunit]
  runit x := by
    simp only [IsoA.trans, AF.iso, wl_seq, Mor.seq_assoc]
    rw [raₐ% G.mul_nat_left]
    simp only [← G.map_seq]
    rw [I.runit, G.runit]

variable (I : Ribbon C) {x y : ℝ}

theorem change_seq_left (h : x = y) (z : ℝ) :
    I.change x y ≫ₐ I.change y z = I.change x z := by
  subst y; simp

theorem change_seq_right (x : ℝ) {y z : ℝ} (h : y = z) :
    I.change x y ≫ₐ I.change y z = I.change x z := by
  subst y; simp

theorem change_mul_right (x y z : ℝ) :
    I.change x y ▷ₐ I.obj z ≫ₐ (I.mul y z).hom =
      (I.mul x z).hom ≫ₐ I.change (x + z) (y + z) := by
  by_cases h : x = y
  · subst y; simp
  · have h' : x + z ≠ y + z := by simpa
    simp [I.change_ne h, I.change_ne h']

theorem change_mul_left (x y z : ℝ) :
    I.obj x ◁ₐ I.change y z ≫ₐ (I.mul x z).hom =
      (I.mul x y).hom ≫ₐ I.change (x + y) (x + z) := by
  by_cases h : y = z
  · subst y; simp
  · have h' : x + y ≠ x + z := by simpa
    simp [I.change_ne h, I.change_ne h']

def changeIso (h : x = y) : IsoA (I.obj x) (I.obj y) where
  hom := I.change x y
  inv := I.change y x
  hom_inv := by subst y; simp
  inv_hom := by subst y; simp

def cancelIso (x : ℝ) : IsoA (I.obj x ⊗ₒ I.obj (-x)) (tUnit C) :=
  (I.mul _ _).trans ((I.changeIso (add_neg_cancel x)).trans I.unit.symm)
