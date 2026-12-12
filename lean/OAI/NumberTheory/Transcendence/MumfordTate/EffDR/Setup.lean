module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Aligned
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BettiSpec

/-!
# Geometry of an integral certificate

In a `Frame`, `U` is a diagram of affine schemes over ℚ, `B` a diagram
of smooth schemes with boundary whose complement is U. `M` over ℤ
has generic fiber B. These are what needs to enter the search.
On M we will use the log structure of functions invertible on U;
so M and B automatically have compatible log structures.

In rectangular shape (`Cech`), all three come from aligned open covers,
M projective at center. The PD complex to be used for a certificate
will see charts (i.e. global sections of these log structures) on the
punctured cubes of M.

For completeness want the extra conditions `Good`, including affineness,
split charts on B: each boundary component irreducible (possibly empty
on a given vertex) and principal. Need not be checked effectively.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Cube

abbrev gen : Sp ℚ ⟶ Sp ℤ := Sp.map (algebraMap ℤ ℚ)

/-- Express the boundary via some finitely many labels. -/
structure Labels {U B : SchFT ℚ} (j : U ⟶ B) where
  n : ℕ
  D : Fin n → B.X.IdealSheafData
  snc : B.π.SNC D
  range : ∀ x, x ∈ Set.range j.hom ↔ ∀ i, x ∉ (D i).support

def Labels.Split {U B : SchFT ℚ} {j : U ⟶ B} (l : Labels j) : Prop :=
  (∀ i, IsPreirreducible ((l.D i).support : Set B.X)) ∧
  ∀ i, ∃ z : B.X.Raw, (∀ x, B.X.RegAt x z) ∧ ∀ x, (l.D i).stalk x = Ideal.span {z x}

structure Frame (I : Type) [SmallCategory I] where
  U : I ⥤ SchFT ℚ
  B : I ⥤ SchFT ℚ
  M : I ⥤ SchFT ℤ
  j : U ⟶ B
  m : SFT.CartNat gen B M
  [affine : ∀ i, IsAffine (U.obj i).X]
  [openImm : ∀ i, IsOpenImmersion (j.app i).hom]
  sn (i) : Nonempty (Labels (j.app i))

namespace Frame

variable {I J : Type} [SmallCategory I] [SmallCategory J] {ι : Type}

attribute [instance] affine openImm

section
variable (F : Frame I)

def pre (t : J ⥤ I) : Frame J where
  U := t ⋙ F.U
  B := t ⋙ F.B
  M := t ⋙ F.M
  j := Functor.whiskerLeft t F.j
  m := ⟨fun i => F.m.app (t.obj i), fun f => F.m.comm (t.map f)⟩
  affine i := F.affine (t.obj i)
  openImm i := F.openImm (t.obj i)
  sn i := F.sn (t.obj i)

instance (i) : Smooth (F.B.obj i).π :=
  (F.sn i).some.snc.smooth

instance (i) : Smooth (F.U.obj i).π := by
  rw [← (F.j.app i).over]
  infer_instance

def projective : Prop :=
  (∀ i, IsProjective (F.M.obj i).π) ∧ ∀ i, IsProjective (F.B.obj i).π

def Room (L : ℕ) : Prop :=
  1 ≤ L ∧
  (∀ i x, (F.B.obj i).π.rdim x < L) ∧
  ∀ i x, (F.U.obj i).π.rdim x < L

def pairObj (h : F.projective) (i : I) : SNC ℚ where
  bar := F.B.obj i
  Label := Fin (F.sn i).some.n
  D := (F.sn i).some.D
  snc := (F.sn i).some.snc
  projective := h.2 i
  U := F.U.obj i
  j := F.j.app i
  range := (F.sn i).some.range

def pair (h : F.projective) : I ⥤ SNC ℚ where
  obj i := F.pairObj h i
  map f := ⟨F.B.map f, F.U.map f, F.j.naturality f⟩
  map_id i := SnPair.Hom.ext (F.B.map_id i)
  map_comp f g := SnPair.Hom.ext (F.B.map_comp f g)

structure Excellent (i) : Prop where
  model : IsAffine (F.M.obj i).X
  bar : IsAffine (F.B.obj i).X
  dense : IsSchemeTheoreticallyDominant (F.m.app i).hom
  split : ∃ l : Labels (F.j.app i), l.Split

end

section
variable (F : Frame (J × Cube ι))

abbrev toCenter (J : Type) [SmallCategory J] (ι : Type) : J ⥤ J × Cube ι :=
  Prod.sectL J empty

abbrev center := F.pre (toCenter J ι)

structure Cech : Prop where
  projective : F.center.projective
  M (j : J) : Covers (vertex F.M j)
  B (j : J) : Covers (vertex F.B j)
  U (j : J) : Covers (vertex F.U j)
  restrict (j : J) (a : Cube ι) :
    IsPullback (F.j.app (j,a)).hom ((vertex F.U j).map (stop a)).hom
      ((vertex F.B j).map (stop a)).hom (F.j.app (j,empty)).hom

def Good : Prop :=
  ∀ (j : J) (a : Cube ι), a.unop.Nonempty → F.Excellent (j,a)

end

end Frame

/-- Rational and integral Betti tests on the refinement. -/
def ExactTest {Y X : Cell (SchFT ℚ)} (f : Y ⟶ X) (i : ℤ) : Prop :=
  Function.Bijective (Refine.pullHB (Sp.pt (algebraMap ℚ ℂ)) ℚ f i) ∧
  Function.Bijective (Refine.pullHB (Sp.pt (algebraMap ℚ ℂ)) ℤ f i)

/-- Geometry variables whose conditions we will be able to check
semidecidably. -/
structure Setup (X : Cell (SchFT ℚ)) (i : ℤ) where
  J : Type
  [cat : SmallCategory J]
  [fin : FinCategory J]
  n : ℕ
  L : ℕ
  A : Cell J
  F : Frame (J × Cube (Fin n))
  cech : F.Cech
  room : F.Room L
  map : A.map F.center.U ⟶ X
  exactTest : ExactTest map i

attribute [instance] Setup.cat Setup.fin

/-- Existence including extra conditions we need never check. -/
class Geometry : Prop where
  excellent (X : Cell (SchFT ℚ)) (i : ℤ) (r : ℕ) :
    ∃ s : Setup X i, r ≤ s.L ∧ s.F.Good

end OAI.NumberTheory.Transcendence.IntegralSearch
