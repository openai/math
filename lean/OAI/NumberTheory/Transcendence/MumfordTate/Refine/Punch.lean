module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Cubify
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeCoh
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.TensorCoh

/-! # Cubical replacement of a cell

Given `A : Cell J` and a diagram on `J × Cube ι`, replace the
center cell by the cell from punctured cubes.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)
namespace OAI.NumberTheory.Transcendence.Cube
open Cell ZArrow

variable {ι : Type} [LinearOrder ι] [Fintype ι] {J C : Type*} [Category* J] [Category* C]
  (F : J × Cube ι ⥤ C) (A : Cell J)

/-- Punctured replacement. -/
@[implicit_reducible]
def punch : Cell C := tensor F A (punctBase ι)

@[simp] lemma punch_ι : (punch F A).ι = (A.ι × Punct ι) := rfl
@[simp] lemma punch_X (i : A.ι × Punct ι) :
    (punch F A).X i = F.obj (A.X i.1, i.2.val) := rfl
@[simp] lemma punch_deg (i : A.ι × Punct ι) :
    (punch F A).deg i = A.deg i.1 + ((i.2.val.unop.card : ℤ) - 1) := rfl

lemma le_punch_deg (i : A.ι × Punct ι) : A.deg i.1 ≤ (punch F A).deg i := by
  rw [punch_deg]; have := i.2.prop.card_pos; omega

omit [LinearOrder ι] [Fintype ι] in
@[inline] abbrev singletonP (k : ι) : Punct ι := ⟨one k, by simp⟩

@[simp] lemma punch_deg_one (i) (k : ι) :
    (punch F A).deg (i,singletonP k) = A.deg i := by simp [singletonP]

lemma eq_singletonP (i) (a : Punct ι)
    (h : (punch F A).deg (i,a) ≤ A.deg i) : ∃ k : ι, a = singletonP k := by
  have : a.val.unop.card = 1 := by
    simp at h; have := a.prop.card_pos; omega
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp this
  exact ⟨k,Subtype.ext (Opposite.unop_injective hk)⟩

def punchAug : punch F A ⟶ A.map (center F) :=
  tensorMap F (𝟙 _) (augBase ι) ≫ (tensorSingleRight F A _).hom

attribute [local implicit_reducible] Prod.sectL

lemma punchAug_f (i j : A.ι) (a : Punct ι) :
    (punchAug F A).f (@Prod.mk (no_index _) (no_index _) i a) j = tensorZ F (delta A.X i j) (d a.val empty) := by
  rw [punchAug, (tensorSingleRight_hom_spot F A _ j).pre]
  simp

lemma punchAug_row (i : A.ι) (k : ι) :
    (punchAug F A).Row (i,singletonP k) i (of (leg (vertex F (A.X i)) k)) := by
  constructor
  · simp [punchAug_f, singletonP, d_eq _ _ (stop _), leg]
  · intro j h; simp [punchAug_f, Ne.symm h]

/-- Cohomological bound from the individual cubes.
Cone vanishing in degrees n and n+1 suffices for bijectivity in degree n. -/
class PunchIso.{vJ,vC,uJ,uC,u} : Prop where
  bijective {ι : Type} [LinearOrder ι] [Fintype ι]
    {J : Type uJ} [Category.{vJ} J] {C : Type uC} [Category.{vC} C]
    (F : J × Cube ι ⥤ C) (A : Cell J)
    (P : Cᵒᵖ ⥤ Cx.{u}) (n : ℤ)
    (h : ∀ (i : A.ι) (k : ℤ), k + A.deg i = n ∨ k + A.deg i = n+1 →
      Subsingleton (((cell (vertex F (A.X i))).coh P).H k)) :
    Function.Bijective ((pull P (punchAug F A)).H n)

end OAI.NumberTheory.Transcendence.Cube
