module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Lens: raw vertical coefficient transfer

One old raw component, a family of new raw components. A lens provides

* an exact length-scaling functor E from the old heart to the step (measured
  ultralimit) of the new hearts;
* witnesses (`Cross`) for comparing an old wire X with a family of new wires X',
  identifying them on evaluation at the designated eyes via E;
* compatibility with passive tensor, and with active whiskering.

Say an old arrow matches a family of new arrows (`Rel`) if the resulting square
with these identifications commutes. Subtlety: not every old arrow need match
anything. We also consider representing with a denominator (`Sail`), a roof
on the new side with a self-map of the source which gives an iso in evaluation.
Compatibility requires these roofs whisker to roofs.

For convenience, crossings need not be unique; all coherence via matching.
Support conditions are separate (`Issues`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {X Y Z : B.N} {X' Y' Z' : ∀ i, (B' i).N}

namespace Lens

/-- Data of a lens. -/
structure Blueprint (e : B.Eye H) (U : UFrame I) (e' : ∀ i, (B' i).Eye (H' i)) where
  E : AF H.C (Heart.step U H').C
  r : ℝ
  r_pos : 0 < r
  scales : E.Scales r
  /-- Wires admitted to comparison. -/
  Cross (X : B.N) (X' : ∀ i, (B' i).N) : Type
  clasp {X : _} {X' : _} (x : Cross X X') :
    Heart.Clasp E (e.eval X) (fun i => (e' i).eval (X' i))
  unit : Cross (tUnit B.N) (fun i => tUnit (B' i).N)
  tensor {X Y : _} {X' Y' : _} (x : Cross X X') (y : Cross Y Y') :
    Cross (X ⊗ₒ Y) (fun i => X' i ⊗ₒ Y' i)

namespace Blueprint

variable (L : Blueprint e U e') (x : L.Cross X X') (y : L.Cross Y Y')

abbrev sail0 (f : B.Arr X Y) (p : ∀ i, (B' i).Arr (X' i) (X' i))
    (g : ∀ i, (B' i).Arr (X' i) (Y' i)) :=
  (L.clasp x).Sail (L.clasp y) (e.map f) (fun i => (e' i).map (p i))
    (fun i => (e' i).map (g i))

abbrev rel0 (f : B.Arr X Y) (f' : ∀ i, (B' i).Arr (X' i) (Y' i)) :=
  (L.clasp x).Rel (L.clasp y) (e.map f) (fun i => (e' i).map (f' i))

abbrev pas0 (f : Mor X Y) (f' : ∀ i, Mor (X' i) (Y' i)) :=
  L.rel0 x y (B.F.map f) (fun i => (B' i).F.map (f' i))

/-- Whiskering and coherence laws. -/
structure Sound : Prop where
  wr {X Y Z : _} {X' Y' Z' : _}
      {x : L.Cross X X'} {y : L.Cross Y Y'} {f : _} {p : _} {g : _}
      (z : L.Cross Z Z') :
    L.sail0 x y f p g →
    L.sail0 (L.tensor x z) (L.tensor y z) (B.A.wr f _)
      (fun i => (B' i).A.wr (p i) _) (fun i => (B' i).A.wr (g i) _)
  wl {X Y Z : _} {X' Y' Z' : _}
      {y : L.Cross Y Y'} {z : L.Cross Z Z'} {f : _} {p : _} {g : _}
      (x : L.Cross X X') :
    L.sail0 y z f p g →
    L.sail0 (L.tensor x y) (L.tensor x z) (B.A.wl _ f)
      (fun i => (B' i).A.wl _ (p i)) (fun i => (B' i).A.wl _ (g i))
  assoc {X Y Z : _} {X' Y' Z' : _}
      (x : L.Cross X X') (y : L.Cross Y Y') (z : L.Cross Z Z') :
    L.pas0 (L.tensor (L.tensor x y) z) (L.tensor x (L.tensor y z))
      (tAssoc _ _ _).hom (fun _ => (tAssoc _ _ _).hom)
  braid {X Y : _} {X' Y' : _} (x : L.Cross X X') (y : L.Cross Y Y') :
    L.pas0 (L.tensor x y) (L.tensor y x)
      (tBraid _ _).hom (fun _ => (tBraid _ _).hom)
  lunit {X : _} {X' : _} (x : L.Cross X X') :
    L.pas0 (L.tensor L.unit x) x (tLUnit _).hom (fun _ => (tLUnit _).hom)
  runit {X : _} {X' : _} (x : L.Cross X X') :
    L.pas0 (L.tensor x L.unit) x (tRUnit _).hom (fun _ => (tRUnit _).hom)

end Blueprint
end Lens

/-- A lens for raw coefficient transfer. -/
structure Lens (e : B.Eye H) (U : UFrame I) (e' : ∀ i, (B' i).Eye (H' i))
    extends Lens.Blueprint e U e' where
  sound : toBlueprint.Sound

namespace Lens

variable (L : Lens e U e') (x : L.Cross X X') (y : L.Cross Y Y') (z : L.Cross Z Z')

/-- Fraction representation with denominator `p`. -/
def Sail (f : B.Arr X Y) (p : ∀ i, (B' i).Arr (X' i) (X' i))
    (g : ∀ i, (B' i).Arr (X' i) (Y' i)) : Prop := L.sail0 x y f p g

/-- Matching arrows. -/
def Rel (f : B.Arr X Y) (f' : ∀ i, (B' i).Arr (X' i) (Y' i)) : Prop :=
  L.rel0 x y f f'

/-- Matching of passive arrows. -/
def Pas (f : Mor X Y) (f' : ∀ i, Mor (X' i) (Y' i)) : Prop :=
  L.Rel x y (B.F.map f) (fun i => (B' i).F.map (f' i))

/-- Fraction representations exist, respecting given regions. -/
def Issues (b : B.S.Region) (b' : ∀ i, (B' i).S.Region) : Prop :=
  ∀ {X Y : _} {X' Y' : _} (x : L.Cross X X') (y : L.Cross Y Y')
    (f : B.Arr X Y), B.s.Supports b f →
    ∃ p g, L.Sail x y f p g ∧
      ∀ i, (B' i).s.Supports (b' i) (p i) ∧ (B' i).s.Supports (b' i) (g i)

theorem rel_iff (f : B.Arr X Y) (f' : ∀ i, (B' i).Arr (X' i) (Y' i)) :
    L.Rel x y f f' ↔
      (L.clasp x).Rel (L.clasp y) (e.map f) (fun i => (e' i).map (f' i)) := .rfl

theorem sail_iff (f : B.Arr X Y) (p : ∀ i, (B' i).Arr (X' i) (X' i))
    (g : ∀ i, (B' i).Arr (X' i) (Y' i)) :
    L.Sail x y f p g ↔
      (L.clasp x).Sail (L.clasp y) (e.map f) (fun i => (e' i).map (p i))
        (fun i => (e' i).map (g i)) := .rfl

open Bench.Eye

theorem rel_aid : L.Rel x x (aid _) (fun _ => aid _) := by
  simp only [rel_iff, map_aid, Heart.Clasp.rel_aid]

theorem rel_zero : L.Rel x y 0 (fun _ => 0) := by
  simp only [rel_iff, map_zero, Heart.Clasp.rel_zero]

theorem pas_aid : L.Pas x x (aid _) (fun _ => aid _) := by simp only [Pas, AF.map_aid, rel_aid]

theorem pas_zero : L.Pas x y 0 (fun _ => 0) := by simp only [Pas, AF.map_zero, rel_zero]

theorem assoc : L.Pas (L.tensor (L.tensor x y) z) (L.tensor x (L.tensor y z))
    (tAssoc _ _ _).hom (fun _ => (tAssoc _ _ _).hom) := L.sound.assoc ..

theorem braid : L.Pas (L.tensor x y) (L.tensor y x)
    (tBraid _ _).hom (fun _ => (tBraid _ _).hom) := L.sound.braid ..

theorem lunit : L.Pas (L.tensor L.unit x) x
    (tLUnit _).hom (fun _ => (tLUnit _).hom) := L.sound.lunit ..

theorem runit : L.Pas (L.tensor x L.unit) x
    (tRUnit _).hom (fun _ => (tRUnit _).hom) := L.sound.runit ..

theorem sail_aid (f : B.Arr X Y) (f' : ∀ i, (B' i).Arr (X' i) (Y' i)) :
    L.Sail x y f (fun _ => aid _) f' ↔ L.Rel x y f f' := by
  simp only [sail_iff, rel_iff, map_aid, Heart.Clasp.sail_aid]

variable {L x y z}

section Active

variable {f : B.Arr X Y} {f' : ∀ i, (B' i).Arr (X' i) (Y' i)}

theorem Rel.clasp (hf : L.Rel x y f f') :
    (L.clasp x).Rel (L.clasp y) (e.map f) (fun i => (e' i).map (f' i)) := hf

theorem Rel.sail (hf : L.Rel x y f f') :
    L.Sail x y f (fun _ => aid _) f' := (sail_aid ..).mpr hf

theorem Rel.seq {g : B.Arr Y Z} {g' : ∀ i, (B' i).Arr (Y' i) (Z' i)}
    (hf : L.Rel x y f f') (hg : L.Rel y z g g') :
    L.Rel x z (f ≫ₐ g) (fun i => f' i ≫ₐ g' i) := by
  simp only [rel_iff, map_seq]
  exact hf.clasp.seq hg.clasp

theorem Rel.add {g : B.Arr X Y} {g' : ∀ i, (B' i).Arr (X' i) (Y' i)}
    (hf : L.Rel x y f f') (hg : L.Rel x y g g') :
    L.Rel x y (f + g) (fun i => f' i + g' i) := by
  simp only [rel_iff, map_add]
  exact hf.clasp.add hg.clasp

theorem Rel.neg (hf : L.Rel x y f f') :
    L.Rel x y (-f) (fun i => -f' i) := by
  simp only [rel_iff, map_neg]
  exact hf.clasp.neg

variable {p : ∀ i, (B' i).Arr (X' i) (X' i)}

theorem Sail.clasp (hf : L.Sail x y f p f') :
    (L.clasp x).Sail (L.clasp y) (e.map f) (fun i => (e' i).map (p i))
      (fun i => (e' i).map (f' i)) := hf

theorem Sail.seq {g : B.Arr Y Z} {g' : ∀ i, (B' i).Arr (Y' i) (Z' i)}
    (hf : L.Sail x y f p f') (hg : L.Rel y z g g') :
    L.Sail x z (f ≫ₐ g) p (fun i => f' i ≫ₐ g' i) := by
  simp only [sail_iff, map_seq]
  exact hf.clasp.seq hg.clasp

theorem Sail.wr (hf : L.Sail x y f p f') (z : L.Cross Z Z') :
    L.Sail (L.tensor x z) (L.tensor y z) (B.A.wr f _)
      (fun i => (B' i).A.wr (p i) _) (fun i => (B' i).A.wr (f' i) _) :=
  L.sound.wr z hf

theorem Rel.wr (hf : L.Rel x y f f') (z : L.Cross Z Z') :
    L.Rel (L.tensor x z) (L.tensor y z) (B.A.wr f _)
      (fun i => (B' i).A.wr (f' i) _) := by
  simpa only [Active.wr_aid, sail_aid] using hf.sail.wr z

theorem Sail.wl (hf : L.Sail x y f p f') (z : L.Cross Z Z') :
    L.Sail (L.tensor z x) (L.tensor z y) (B.A.wl _ f)
      (fun i => (B' i).A.wl _ (p i)) (fun i => (B' i).A.wl _ (f' i)) :=
  L.sound.wl z hf

theorem Rel.wl (hf : L.Rel x y f f') (z : L.Cross Z Z') :
    L.Rel (L.tensor z x) (L.tensor z y) (B.A.wl _ f)
      (fun i => (B' i).A.wl _ (f' i)) := by
  simpa only [Active.wl_aid, sail_aid] using hf.sail.wl z

end Active

section Passive

variable {f : Mor X Y} {f' : ∀ i, Mor (X' i) (Y' i)}

theorem Pas.rel (hf : L.Pas x y f f') :
    L.Rel x y (B.F.map f) (fun i => (B' i).F.map (f' i)) := hf

theorem Pas.seq {g : Mor Y Z} {g' : ∀ i, Mor (Y' i) (Z' i)}
    (hf : L.Pas x y f f') (hg : L.Pas y z g g') :
    L.Pas x z (f ≫ₐ g) (fun i => f' i ≫ₐ g' i) := by
  simp only [Pas, AF.map_seq]
  exact hf.rel.seq hg.rel

theorem Pas.add {g : Mor X Y} {g' : ∀ i, Mor (X' i) (Y' i)}
    (hf : L.Pas x y f f') (hg : L.Pas x y g g') :
    L.Pas x y (f + g) (fun i => f' i + g' i) := by
  simp only [Pas, AF.map_add]
  exact hf.rel.add hg.rel

theorem Pas.neg (hf : L.Pas x y f f') :
    L.Pas x y (-f) (fun i => -f' i) := by
  simp only [Pas, AF.map_neg]
  exact hf.rel.neg
theorem Pas.wr (hf : L.Pas x y f f') (z : L.Cross Z Z') :
    L.Pas (L.tensor x z) (L.tensor y z) (f ▷ₐ _) (fun i => f' i ▷ₐ _) := by
  simpa only [Pas, Active.wr_passive] using hf.rel.wr z

theorem Pas.wl (hf : L.Pas x y f f') (z : L.Cross Z Z') :
    L.Pas (L.tensor z x) (L.tensor z y) (_ ◁ₐ f) (fun i => _ ◁ₐ f' i) := by
  simpa only [Pas, Active.wl_passive] using hf.rel.wl z

theorem Pas.inv {a : IsoA X Y} {a' : ∀ i, IsoA (X' i) (Y' i)}
    (ha : L.Pas x y a.hom (fun i => (a' i).hom)) :
    L.Pas y x a.inv (fun i => (a' i).inv) :=
  Heart.Clasp.Rel.inv (x := L.clasp x) (y := L.clasp y)
    (e := e.eval.iso a) (e' := fun i => (e' i).eval.iso (a' i)) ha

theorem Pas.tensor {W : B.N} {W' : ∀ i, (B' i).N} {w : L.Cross W W'}
    {g : Mor Z W} {g' : ∀ i, Mor (Z' i) (W' i)}
    (hf : L.Pas x y f f') (hg : L.Pas z w g g') :
    L.Pas (L.tensor x z) (L.tensor y w) (f ⊗ₐ g) (fun i => f' i ⊗ₐ g' i) := by
  simpa only [wr_seq_wl] using (hf.wr z).seq (hg.wl y)

end Passive

variable (L x y z)

theorem assoc_inv : L.Pas (L.tensor x (L.tensor y z)) (L.tensor (L.tensor x y) z)
    (tAssoc _ _ _).inv (fun _ => (tAssoc _ _ _).inv) := (L.assoc x y z).inv

theorem braid_inv : L.Pas (L.tensor y x) (L.tensor x y)
    (tBraid _ _).inv (fun _ => (tBraid _ _).inv) := (L.braid x y).inv

theorem lunit_inv : L.Pas x (L.tensor L.unit x)
    (tLUnit _).inv (fun _ => (tLUnit _).inv) := (L.lunit x).inv

theorem runit_inv : L.Pas x (L.tensor x L.unit)
    (tRUnit _).inv (fun _ => (tRUnit _).inv) := (L.runit x).inv


variable {K : Ac.{0}} [Tensor K]

/-- A common category of global wires in the lens. -/
structure From (G : TFun K B.N) (G' : ∀ i, TFun K (B' i).N) where
  cross (X : K) : L.Cross (G X) (fun i => G' i X)
  map {X Y : K} (f : Mor X Y) :
    L.Pas (cross X) (cross Y) (G.map f) (fun i => (G' i).map f)
  mul (X Y : K) :
    L.Pas (L.tensor (cross X) (cross Y)) (cross (X ⊗ₒ Y))
      (G.mul _ _).hom (fun i => ((G' i).mul _ _).hom)
  unit : L.Pas L.unit (cross (tUnit K)) G.unit.hom (fun i => (G' i).unit.hom)

end Lens
end OAI.NumberTheory.Langlands.LatticeModifications
