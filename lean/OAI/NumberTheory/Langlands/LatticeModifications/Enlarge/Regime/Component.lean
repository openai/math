module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime.Reprise
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichSlice
public import OAI.NumberTheory.Langlands.Mor.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Link.LinkedRadix

/-!
# Arithmetic components for the escaped regime

We need only a few of the conditions in the manuscript's rich arithmetic.
Here we single out the ones needed; notably we can do without any separation
hypothesis on components and don't need to assume completeness of torsion
subobject lattices.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime

open ArithmeticIntersections Arith Arith.Tiling
open scoped Ac

/-- The twist of degree one with its two sections. -/
def Pencil (R : Arith) : Prop :=
  ∃ L : R.C, IsBundle L ∧ R.deg L = 1 ∧
    Nonempty (IsoA (R.η L) (tUnit R.G)) ∧
    ∃ a b : Mor (tUnit R.C) L, (bip.desc a b).Epic

/-- Splitting and matching after adjoining an extra factor (battery).
In application `j` goes from neutral to generic coefficients of a based
restriction. -/
structure BatteriesVia {N G : Ac.{0}} [Abel N] [Measured N] [Tensor G]
    [Abel G] [Measured G] (j : AF N G) : Prop where
  matching (X Y : G) (h : len G X = len G Y) :
    ∃ P : N, len N P = 1 ∧ Nonempty (IsoA (j P ⊗ₒ X) (j P ⊗ₒ Y))
  splits {X Y : G} (f : Mor X Y) (e : f.Epic) :
    ∃ P : N, len N P = 1 ∧ (j P ◁ₐ f).SplitEpi

/-- Internal criterion sufficient for a component. -/
structure Component (R : Arith) : Prop where
  full : Full R
  trim : Trimmed R
  pencil : Pencil R
  lengths : AllLengths R.N
  tiled : ∃ V : R.N, len R.N V = 1 ∧ ∃ f : Mor V V, Tiles f
  batteries : BatteriesVia R.nGen

/-- Assembly from conditions in the manuscript. `based` is meant to apply to
the based restrictions of rich arithmetics in `law:external`. -/
class ComponentAPI : Prop where
  powers (R : Arith) [Compatible R] [IsDense R] [Trimmed R] :
    Nonempty (TrimPower R) ∧ Nonempty (TrimPower R.based)
  based {R : Arith} [Compatible R] [IsDense R] [Trimmed R] [AllLengths R.N]
      (pen : Pencil R)
      (ret : (∃ p : TrimPower R, Reprise p) ∨ (∃ p : TrimPower R.based, Reprise p))
      (bat : BatteriesVia R.based.nGen) :
    Component R.based

/-- Get a pencil by the transition at each of two coprime places.
Only a single-width line identification is needed. -/
theorem Pencil.of_places {R : Arith} {v w : R.Place} {t : ℝ}
    (ht : 0 ≤ t) (hwt : v.weight * t = 1) (hcp : v.Coprime w)
    (d : IsoA (w.line t) (v.line t)) :
    Pencil R := by
  let e := w.lineUnit.trans v.lineUnit.symm
  let a := v.step 0 t
  let b := e.inv ≫ₐ w.step 0 t ≫ₐ d.hom
  let u := v.lineUnit.inv
  have eq : bip.map u u ≫ₐ bip.desc a b = bip.desc (u ≫ₐ a) (u ≫ₐ b) :=
    bip.ext_out (by simp) (by simp)
  refine ⟨v.line t, (v.lineBundle t).isBundle, (v.path_deg t).trans hwt,
    ⟨(v.lineBundle t).iso⟩, u ≫ₐ a, u ≫ₐ b, ?_⟩
  rw [← eq]
  exact (bip.epic_map v.lineUnit.inv_epic v.lineUnit.inv_epic).seq
    (Place.Link.epic_steps hcp ht e d)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime
