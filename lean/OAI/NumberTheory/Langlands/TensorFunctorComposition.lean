module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Composition of additive tensor functors

Use `F.seq G` (diagrammatic order) for `AF`, `STFun` or `TFun`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D E : Ac}

namespace STFun

@[instance_reducible]
def id (C : Ac) [SemTensor C] : STFun C C where
  toAF := AF.id C
  mul X Y := IsoA.refl _
  mul_nat := by simp [AF.id, IsoA.refl]
  assoc := by simp [AF.id, IsoA.refl]
  braid := by simp [AF.id, IsoA.refl]

variable [SemTensor C] [SemTensor D] [SemTensor E]

theorem mul_nat_right (F : STFun C D) {X Y} (f : Mor X Y) (Z : C) :
    F.map f ▷ₐ F Z ≫ₐ (F.mul _ _).hom = (F.mul _ _).hom ≫ₐ F.map (f ▷ₐ Z) := by
  rw [← F.map_aid Z, F.mul_nat]

theorem mul_nat_left (F : STFun C D) (X) {Y Z} (g : Mor Y Z) :
    F X ◁ₐ F.map g ≫ₐ (F.mul _ _).hom = (F.mul _ _).hom ≫ₐ F.map (X ◁ₐ g) := by
  rw [← F.map_aid X, F.mul_nat]

/-- Composition, first F then G. -/
@[instance_reducible]
def seq (F : STFun C D) (G : STFun D E) : STFun C E where
  toAF := F.toAF.seq G.toAF
  mul X Y := (G.mul _ _).trans (G.iso (F.mul X Y))
  mul_nat f g := by
    dsimp only [AF.seq, IsoA.trans, AF.iso]
    rw [Mor.seq_assoc, raₐ% G.mul_nat, ← G.map_seq, F.mul_nat, G.map_seq]
  assoc X Y Z := by
    simp only [AF.seq, IsoA.trans, AF.iso, wr_seq, wl_seq, Mor.seq_assoc]
    rw [raₐ% G.mul_nat_right, raₐ% G.mul_nat_left]
    simp only [← G.map_seq]
    rw [F.assoc, G.map_seq, raₐ% G.assoc]
  braid X Y := by
    simp only [AF.seq, IsoA.trans, AF.iso, Mor.seq_assoc]
    rw [← G.map_seq, F.braid, G.map_seq, raₐ% G.braid]

@[simp] theorem id_toAF : (id C).toAF = AF.id C := rfl
@[simp] theorem id_mul (X Y : C) : (id C).mul X Y = IsoA.refl _ := rfl

@[simp] theorem seq_toAF (F : STFun C D) (G : STFun D E) :
    (F.seq G).toAF = F.toAF.seq G.toAF := rfl

@[simp] theorem seq_mul (F : STFun C D) (G : STFun D E) (X Y : C) :
    (F.seq G).mul X Y = (G.mul _ _).trans (G.iso (F.mul X Y)) := rfl

end STFun

namespace TFun

@[instance_reducible]
def id (C : Ac) [Tensor C] : TFun C C where
  toSTFun := STFun.id C
  unit := IsoA.refl _
  lunit := by simp [STFun.id, AF.id, IsoA.refl]
  runit := by simp [STFun.id, AF.id, IsoA.refl]

variable [Tensor C] [Tensor D] [Tensor E]

/-- Composition, first F then G. -/
@[instance_reducible]
def seq (F : TFun C D) (G : TFun D E) : TFun C E where
  toSTFun := F.toSTFun.seq G.toSTFun
  unit := G.unit.trans (G.iso F.unit)
  lunit X := by
    simp only [STFun.seq, AF.seq, IsoA.trans, AF.iso, wr_seq, Mor.seq_assoc]
    rw [raₐ% G.mul_nat_right]
    simp only [← G.map_seq]
    rw [F.lunit, G.lunit]
  runit X := by
    simp only [STFun.seq, AF.seq, IsoA.trans, AF.iso, wl_seq, Mor.seq_assoc]
    rw [raₐ% G.mul_nat_left]
    simp only [← G.map_seq]
    rw [F.runit, G.runit]

@[simp] theorem id_toSTFun : (id C).toSTFun = STFun.id C := rfl
@[simp] theorem id_unit : (id C).unit = IsoA.refl _ := rfl

@[simp] theorem seq_toSTFun (F : TFun C D) (G : TFun D E) :
    (F.seq G).toSTFun = F.toSTFun.seq G.toSTFun := rfl

@[simp] theorem seq_unit (F : TFun C D) (G : TFun D E) :
    (F.seq G).unit = G.unit.trans (G.iso F.unit) := rfl

end TFun

end OAI.NumberTheory.Langlands
