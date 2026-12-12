module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PreparationSyntax
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ThermalParameters
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Syntax

/-!
# Rendering a SeedTree to an arithmetic Seed

Product relabelings to maintain tensor order: the output register
is always the row of labels tensor the assembled pile of modes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open VolumeComparison OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped Alphabet

structure ArithmeticPlans (ι : Type) where
  k : ℝ
  l : ι → ℕ
  /-- One mode factor (including sector). -/
  M : Reg ι

variable {ι : Type} (K : ArithmeticPlans ι)

namespace ArithmeticPlans

@[simp] def modes : Pile → Reg ι
  | .one => K.M
  | .join p q => (modes p).prod (modes q)

variable [Digit]

abbrev row (X : Type) [Alphabet X] := rowReg K.l X

abbrev table (X : Type) [Alphabet X] (p : Pile) :=
  (K.row X).prod (K.modes p)

/-- Layout at transport gate. -/
abbrev slot (P : SeedTable) (j : P.Tag) :=
  ((K.row (P.M j)).prod (K.row (P.E j))).prod K.M

def serve (P : SeedTable) (j : P.Tag) (i : ι) :
    K.slot P j i ≃ K.table (P.M j × P.E j) .one i :=
  (rowZip K.l _ _ i).prodCongr (.refl _)

variable (X Y : Type) [Alphabet X] [Alphabet Y]

def join (p q : Pile) (i : ι) :
    (K.table X p).prod (K.table Y q) i ≃ K.table (X × Y) (.join p q) i :=
  (Equiv.prodProdProdComm ..).trans ((rowZip K.l _ _ i).prodCongr (.refl _))

variable {X Y}

def send (p : Pile) (e : X ≃ Y) (i : ι) :
    K.table X p i ≃ K.table Y p i :=
  (rowMap K.l e i).prodCongr (.refl _)

abbrev GateEvaluation (P : SeedTable) (G : Reg ι → Type*) :=
  ∀ j : P.Tag, G (K.slot P j)

variable (G : Reg ι → Type*)

@[simp] def lay : {X : Type} → [Alphabet X] → SeedExpr X → Seed G (K.row X)
  | _, _, @SeedExpr.tile (_) _ (_) t => .ghz _ (fun _ => 0) (fun _ => K.k * max t 0)
  | _, _, @SeedExpr.tensor (_) _ _ (_) (_) a b =>
      .perm (rowZip K.l _ _) (.tensor (lay a) (lay b))
  | _, _, @SeedExpr.perm (_) _ _ (_) (_) e a =>
      .perm (rowMap K.l e) (lay a)

variable {P : SeedTable} {G} (g : K.GateEvaluation P G)

@[simp] def clippedMesh :
    {X : Type} → [Alphabet X] → {p : Pile} → SeedLeaf P X p → Seed G (K.table X p)
  | _, _, _, @SeedLeaf.known (_) _ _ (_) p e =>
      .tensor (K.lay G e) (.O (K.modes p))
  | _, _, _, .shot j e =>
      .perm (K.serve P j)
        (.gate (.leaf (g j))
          (.tensor (.tensor (.O (K.row (P.M j))) (K.lay G e)) (.O K.M)))
  | _, _, _, @SeedLeaf.tensor (_) _ _ _ (_) (_) _ _ a b =>
      .perm (K.join _ _ _ _) (.tensor (clippedMesh a) (clippedMesh b))
  | _, _, _, @SeedLeaf.perm (_) _ _ _ (_) (_) _ e a =>
      .perm (K.send _ e) (clippedMesh a)

variable {p : Pile}

@[simp] def render : SeedTree P X p → Seed G (K.table X p)
  | .leaf a => K.clippedMesh g a
  | .seg t a b => .seg (fun _ => t ()) (render a) (render b)

variable {G' : Reg ι → Type*}

lemma map_lay (f : ∀ X, G X → G' X) (e : SeedExpr X) :
    (K.lay G e).map f = K.lay G' e := by
  induction e <;> simp [*]

lemma map_bake (f : ∀ X, G X → G' X) (a : SeedLeaf P X p) :
    (K.clippedMesh g a).map f = K.clippedMesh (fun j => f _ (g j)) a := by
  induction a <;> simp [map_lay, *]

lemma map_render (f : ∀ X, G X → G' X) (a : SeedTree P X p) :
    (K.render g a).map f = K.render (fun j => f _ (g j)) a := by
  induction a <;> simp [map_bake, *]

variable {F : ∀ X, G X → Prop}

lemma all_lay (e : SeedExpr X) : (K.lay G e).All F := by
  induction e <;> simp [*]

lemma all_bake (h : ∀ j, F _ (g j)) (a : SeedLeaf P X p) : (K.clippedMesh g a).All F := by
  induction a <;> simp [all_lay, *]

lemma all_render (h : ∀ j, F _ (g j)) (a : SeedTree P X p) : (K.render g a).All F := by
  induction a <;> simp [all_bake _ _ h, *]

lemma all_known (p : Pile) (e : SeedExpr X) :
    (K.render g (.known p e)).All F := by simp [SeedTree.known, all_lay]

end ArithmeticPlans

variable [Digit]

lemma powered_row (X : Type) [Alphabet X] : Powered Digit.val (K.row X) := by
  obtain ⟨m, h⟩ := Alphabet.card (X := X)
  intro i
  exact ⟨m * K.l i, by rw [ArithmeticPlans.row, card_rowReg, h, pow_mul]⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
