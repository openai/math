module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Chow
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
public import OAI.NumberTheory.Transcendence.Geo.PD.Defs

/-! # Support API and cycle test patches -/

@[expose] public section
noncomputable section

open CategoryTheory TopologicalSpace OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {X Y T : SFT S}

/-- Inverse image of closed set. -/
abbrev Hom.preclosed (f : X ⟶ Y) (W : Closeds Y.X) : Closeds X.X :=
  W.preimage f.hom.continuous

lemma Hom.preclosed_mono (f : X ⟶ Y) : Monotone f.preclosed :=
  fun _ _ h _ hx => h hx

lemma preclosed_comp (f : X ⟶ Y) (g : Y ⟶ T) (A) :
    (f ≫ g).preclosed A = f.preclosed (g.preclosed A) := rfl

lemma Hom.preclosed_sup (f : X ⟶ Y) (W W' : Closeds Y.X) :
    f.preclosed (W ⊔ W') = f.preclosed W ⊔ f.preclosed W' := rfl

lemma preclosed_id (Z : Closeds X.X) :
    Hom.preclosed (𝟙 X) Z = Z := rfl

variable [IsLocallyNoetherian S]
variable {Z : Closeds X.X} {W : Closeds Y.X} {A : Closeds T.X}

abbrev complSub (X : SFT S) (Z : Closeds X.X) := X.openSub Z.compl
abbrev complImm (X : SFT S) (Z : Closeds X.X) : X.complSub Z ⟶ X := X.openImm _

def Hom.mapCompl (f : X ⟶ Y) (h : f.preclosed W ≤ Z) :
    X.complSub Z ⟶ Y.complSub W :=
  f.openSub _ _ (fun _ hx hy => hx (h hy))

@[reassoc]
lemma Hom.mapCompl_imm (f : X ⟶ Y) (h : f.preclosed W ≤ Z) :
    f.mapCompl h ≫ Y.complImm W = X.complImm Z ≫ f :=
  f.openSub_imm ..

lemma mapCompl_id :
    Hom.mapCompl (𝟙 X) (le_refl Z) = 𝟙 _ :=
  openSub_id _

lemma comp_mapCompl (f : X ⟶ Y) (g : Y ⟶ T)
    (h : f.preclosed W ≤ Z) (k : g.preclosed A ≤ W) :
    f.mapCompl h ≫ g.mapCompl k =
      (f ≫ g).mapCompl ((f.preclosed_mono k).trans h) :=
  openSub_comp ..

/-- Cohomology supported on Z. -/
abbrev suppH (X : SFT S) (s : S.pt ℂ) (R : Type) [Ring R] (Z : Closeds X.X) (i : ℤ) :=
  relCohom R ((X.complImm Z).an s) i

variable {s : S.pt ℂ} {R : Type} [Ring R] {i : ℤ}

def Hom.pullSupp (f : X ⟶ Y) (h : f.preclosed W ≤ Z) :
    Y.suppH s R W i →ₗ[R] X.suppH s R Z i :=
  relPullH R _ _ _ _ (an_comm s (f.mapCompl_imm h).symm) i

lemma Hom.pullSupp_def (f : X ⟶ Y) (h : f.preclosed W ≤ Z) :
    f.pullSupp h = relPullH R _ _ _ _ (an_comm s (f.mapCompl_imm h).symm) i := rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma pullSupp_id (x : X.suppH s R Z i) :
    Hom.pullSupp (𝟙 X) (le_refl Z) x = x := by
  simp [Hom.pullSupp_def, mapCompl_id]

set_option backward.isDefEq.respectTransparency false in
lemma Hom.pullSupp_pullSupp (f : X ⟶ Y) (g : Y ⟶ T)
    (h : f.preclosed W ≤ Z) (k : g.preclosed A ≤ W)
    (x : T.suppH s R A i) :
    f.pullSupp h (g.pullSupp k x) =
      (f ≫ g).pullSupp ((f.preclosed_mono k).trans h) x := by
  simp only [Hom.pullSupp_def, relPullH_comp_apply, ← comp_an, comp_mapCompl]

def enlargeSupp {Z' : Closeds X.X} (h : Z ≤ Z') :
    X.suppH s R Z i →ₗ[R] X.suppH s R Z' i :=
  Hom.pullSupp (𝟙 X) h

@[simp] lemma enlargeSupp_refl (x : X.suppH s R Z i) :
    enlargeSupp le_rfl x = x := pullSupp_id x

set_option backward.isDefEq.respectTransparency false in
lemma enlargeSupp_enlargeSupp {Z' Z'' : Closeds X.X} (h : Z ≤ Z') (h' : Z' ≤ Z'')
    (x : X.suppH s R Z i) :
    enlargeSupp h' (enlargeSupp h x) = enlargeSupp (h.trans h') x := by
  simp only [enlargeSupp, Hom.pullSupp_pullSupp, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
lemma Hom.enlargeSupp_pullSupp (f : X ⟶ Y) (h : f.preclosed W ≤ Z) {Z'} (k : Z ≤ Z')
    (x : Y.suppH s R W i) :
    enlargeSupp k (f.pullSupp h x) = f.pullSupp (h.trans k) x := by
  simp only [enlargeSupp, Hom.pullSupp_pullSupp, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
lemma Hom.pullSupp_enlargeSupp (f : X ⟶ Y) {W'} (k : W ≤ W') (h : f.preclosed W' ≤ Z)
    (x : Y.suppH s R W i) :
    f.pullSupp h (enlargeSupp k x) = f.pullSupp ((f.preclosed_mono k).trans h) x := by
  simp only [enlargeSupp, Hom.pullSupp_pullSupp, Category.comp_id]

abbrev redSub (X : SFT S) (Z : Closeds X.X) :=
  X.closedSub (.vanishingIdeal Z)

abbrev redImm (X : SFT S) (Z : Closeds X.X) : X.redSub Z ⟶ X :=
  X.closedImm _

/-- The reduced subscheme on Z is smooth of pure codimension a in smooth X. -/
abbrev RedThom (X : SFT S) (Z : Closeds X.X) (a : ℕ) :=
  ThomPair (X.redImm Z) (X.complImm Z) a

end AlgebraicGeometry.SFT

namespace AlgebraicGeometry.SFT

variable {k : Type} [Field k]

/-- Test patches for cycle classes supported on Z:
an open of X meeting Z in a smooth irreducible piece of pure codimension a. -/
structure CycleTest (X : SchFT k) (a : ℕ) (Z : Closeds X.X) where
  U : SchFT k
  u : U ⟶ X
  isOpen : IsOpenImmersion u.hom
  thom : U.RedThom (u.preclosed Z) a
  gen : U.X
  generic : IsGenericPoint gen (u.preclosed Z)

namespace CycleTest

variable {X : SchFT k} {a : ℕ} {Z : Closeds X.X} (t : X.CycleTest a Z)

abbrev W := t.u.preclosed Z
abbrev x := t.u.hom t.gen

end CycleTest

end AlgebraicGeometry.SFT
