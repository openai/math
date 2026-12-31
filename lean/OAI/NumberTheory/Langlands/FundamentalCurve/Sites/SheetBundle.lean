module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sheet
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic

/-!
# Bundles and representations on sheets
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

variable {S T : Type} {P : Sheet D S} {Q : Sheet D T}

variable {ι j n : Type} [Fintype ι] [Fintype j] [Fintype n]
  [DecidableEq ι] [DecidableEq j] [DecidableEq n]

/-- Frame group with its usual topology. -/
abbrev FrameGL (ι : Type) [Fintype ι] [DecidableEq ι] := (Matrix ι ι ℂ)ˣ

/-- Framed complex bundle on a sheeted cover.
Think of S as the fiber at each test (in the chosen ordering),
and ι the basis indices on each sheet s : S.
Restriction along f uses faithful relabelling (P.trans) of the sheets,
and continuous transition matrices on each (indexed by the **input** sheet). -/
structure SheetBundle (P : Sheet D S) (ι : Type) [Fintype ι] [DecidableEq ι] where
  mat {X Y : D.Test} (f : X ⟶ Y) : C(X.base.space, S → FrameGL ι)
  mat_id (X : D.Test) (x s) : mat (𝟙 X) x s = 1
  mat_comp {X Y Z : D.Test} (f : X ⟶ Y) (g : Y ⟶ Z) (x s) :
    mat (f ≫ g) x s = mat f x (P.trans g (locMap f x) s) * mat g (locMap f x) s

attribute [simp] SheetBundle.mat_id SheetBundle.mat_comp

namespace SheetBundle

def pull (B : SheetBundle P ι) (F : DisplayMap E D) : SheetBundle (P.pull F) ι where
  mat f := B.mat (F.map f)
  mat_id _ _ _ := by rw [F.map_id, B.mat_id]
  mat_comp _ _ _ _ := by rw [F.map_comp, B.mat_comp, locMap_map]; rfl

def reindex (B : SheetBundle P ι) (a : SheetMap Q P) : SheetBundle Q ι where
  mat {X Y} f := ⟨fun x t => B.mat f x (a.val Y (locMap f x) t),
    continuous_pi fun t => continuous_read (B.mat f).continuous
      (((a.locally Y).comp (· t)).comp_continuous (locMap f).continuous)⟩
  mat_id _ _ _ := B.mat_id _ _ _
  mat_comp := by
    intro X Y Z f g x t
    change B.mat (f ≫ g) x (a.val Z (locMap (f ≫ g) x) t) = _
    rw [B.mat_comp, locMap_comp, ContinuousMap.comp_apply, ← a.natural]
    rfl

/-- Morphism. -/
@[ext]
structure Hom (B : SheetBundle P ι) (B' : SheetBundle P j) where
  val (X : D.Test) : C(X.base.space, S → Matrix j ι ℂ)
  natural {X Y : D.Test} (f : X ⟶ Y) (x s) :
    val X x (P.trans f x s) * (B.mat f x s).val =
      (B'.mat f x s).val * val Y (locMap f x) s

namespace Hom

variable {B : SheetBundle P ι} {B' : SheetBundle P j} {B'' : SheetBundle P n}

def id (B : SheetBundle P ι) : Hom B B where
  val _ := .const _ 1
  natural _ _ _ := (Matrix.one_mul _).trans (Matrix.mul_one _).symm

def comp (b : Hom B' B'') (a : Hom B B') : Hom B B'' where
  val X := ⟨fun x s => b.val X x s * a.val X x s, continuous_pi fun s =>
    ((continuous_apply s).comp (b.val X).continuous).matrix_mul
      ((continuous_apply s).comp (a.val X).continuous)⟩
  natural f x s := by
    simp only [ContinuousMap.coe_mk]
    rw [Matrix.mul_assoc, a.natural, ← Matrix.mul_assoc, b.natural, Matrix.mul_assoc]

end Hom
end SheetBundle

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {σ : Sheeting G S} {τ : Sheeting G T}

/-- Representation on sheets. Matrices indexed by the input sheet. -/
structure SheetRep (σ : Sheeting G S) (ι : Type) [Fintype ι] [DecidableEq ι] where
  mat : C(G, S → FrameGL ι)
  mat_one s : mat 1 s = 1
  mat_mul (g h : G) (s) : mat (g*h) s = mat g (σ h s) * mat h s

attribute [simp] SheetRep.mat_one SheetRep.mat_mul

namespace SheetRep

variable (V : SheetRep σ ι) (V' : SheetRep σ j) (L : TransLaw D G)

def bundle : SheetBundle (L.push σ) ι where
  mat f := V.mat.comp (L.trans f)
  mat_id _ _ _ := by simp
  mat_comp _ _ _ _ := by simp

@[simp]
theorem bundle_mat (f : X ⟶ Y) (x) : (V.bundle L).mat f x = V.mat (L.trans f x) := rfl


def pull (φ : H →ₜ* G) : SheetRep (σ.comp φ) ι where
  mat := V.mat.comp ⟨φ, φ.continuous⟩
  mat_one _ := by simp
  mat_mul _ _ _ := by simp

def reindex {f : T → S} (hf : SheetEquivariance τ σ f) : SheetRep τ ι where
  mat := ⟨fun g t => V.mat g (f t),
    continuous_pi fun _ => (continuous_apply _).comp V.mat.continuous⟩
  mat_one _ := V.mat_one _
  mat_mul _ _ _ := by simp [hf _ _]

def Intertwines (a : S → Matrix j ι ℂ) : Prop :=
  ∀ (g : G) (s), a (σ g s) * (V.mat g s).val = (V'.mat g s).val * a s

namespace Intertwines

theorem id : V.Intertwines V (fun _ => 1) :=
  fun _ _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm

variable {V V'} {a : S → Matrix j ι ℂ}

theorem comp {V'' : SheetRep σ n} {b} (hb : V'.Intertwines V'' b)
    (ha : V.Intertwines V' a) : V.Intertwines V'' (fun s => b s * a s) :=
  fun _ _ => by rw [Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hb, Matrix.mul_assoc]

def hom (h : V.Intertwines V' a) (L : TransLaw D G) :
    (V.bundle L).Hom (V'.bundle L) where
  val _ := .const _ a
  natural _ _ := h _

end Intertwines
end SheetRep

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
