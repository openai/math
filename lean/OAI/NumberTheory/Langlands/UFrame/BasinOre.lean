module
public import OAI.NumberTheory.Langlands.Brew
public import OAI.NumberTheory.Langlands.Wires.Window
public import OAI.CategoryTheory.Langlands.GeneratorMap.Mineral

/-! Raw throughs generate arrows between panels as fractions. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame
open scoped Ac

variable [Serre.Available.{0}] {I : Type} (U : UFrame I) (P : I → Cloud)
  [Brew] (w : ℝ)

abbrev Shaft (X Y : (U.brew P).N) :=
  ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y)

abbrev shaft (X Y : (U.brew P).N) (f : U.Shaft P X Y) :=
  (U.brew P).W.paneCoeff (le_refl w) (U.bmat P X Y f)

theorem shaft_aid (X) : U.shaft P w X X (fun _ ↦ aid _) = aid _ := by
  rw [shaft, bmat_aid, Wires.paneCoeff_aid]

theorem shaft_seq (X Y Z) (f : U.Shaft P X Y) (g : U.Shaft P Y Z) :
    U.shaft P w X Z (fun i ↦ f i ≫ₐ g i) =
      U.shaft P w X Y f ≫ₐ U.shaft P w Y Z g := by
  rw [shaft, bmat_seq, Wires.paneCoeff_seq]

theorem shaft_add (X Y) (f g : U.Shaft P X Y) :
    U.shaft P w X Y (fun i ↦ f i + g i) = U.shaft P w X Y f + U.shaft P w X Y g := by
  rw [shaft, bmat_add, Wires.paneCoeff_add]

theorem shaft_frac (X Y : (U.brew P).N)
    (f : Mor ((U.brew P).W.panel w X) ((U.brew P).W.panel w Y)) :
    ∃ a b, (U.bmat P X X a).IsIso ∧ (U.shaft P w X X a).IsIso ∧
      U.shaft P w X X a ≫ₐ f = U.shaft P w X Y b := by
  obtain ⟨g, rfl⟩ := (U.brew P).W.paneCoeff_surjective _ f
  obtain ⟨a, b, h, e⟩ := U.bmat_clear P X Y g
  refine ⟨a, b, h, ?_, ?_⟩
  · obtain ⟨v, s, t⟩ := h
    refine ⟨(U.brew P).W.paneCoeff _ v, ?_, ?_⟩
    · rw [shaft, ← Wires.paneCoeff_seq, s, Wires.paneCoeff_aid]
    · rw [shaft, ← Wires.paneCoeff_seq, t, Wires.paneCoeff_aid]
  · rw [shaft, ← Wires.paneCoeff_seq, e]

structure Mine (D : Ac) where
  obj : (U.brew P).N → D
  send (X Y) : U.Shaft P X Y → Mor (obj X) (obj Y)
  aid (X) : send X X (fun _ ↦ Langlands.aid _) = Langlands.aid _
  seq (X Y Z) (f g) :
    send X Z (fun i ↦ f i ≫ₐ g i) = send X Y f ≫ₐ send Y Z g
  add (X Y f g) : send X Y (fun i ↦ f i + g i) = send X Y f + send X Y g
  respects (X Y f g) : U.shaft P w X Y f = U.shaft P w X Y g → send X Y f = send X Y g
  inv (X f) : (U.bmat P X X f).IsIso → (send X X f).IsIso


namespace Mine

open CategoryTheory.Langlands

variable {U P w} {D : Ac} (m : U.Mine P w D)

def ore : GeneratorMap.Mineral ((U.brew P).W.panel w).obj m.obj where
  has {X Y} f g := ∃ a, U.shaft P w X Y a = f ∧ m.send X Y a = g
  unique := by
    rintro X Y f g h ⟨_, rfl, rfl⟩ ⟨_, e, rfl⟩
    exact m.respects _ _ _ _ e.symm
  unit X := ⟨_, U.shaft_aid .., m.aid X⟩
  seq := by
    rintro X Y Z f g u v ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩
    exact ⟨_, U.shaft_seq .., m.seq ..⟩
  add := by
    rintro X Y f g u v ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩
    exact ⟨_, U.shaft_add .., m.add ..⟩
  frac {X Y} f := by
    obtain ⟨a, b, h, k, e⟩ := U.shaft_frac P w X Y f
    exact ⟨_, _, _, k, m.inv _ _ h, ⟨_, rfl, rfl⟩, ⟨_, e.symm, rfl⟩⟩


@[expose] def gen := m.ore.refineMap

theorem map_shaft (X Y) (f) : m.gen.map (U.shaft P w X Y f) = m.send X Y f :=
  m.ore.send_eq ⟨_, rfl, rfl⟩

end Mine
end OAI.NumberTheory.Langlands.UFrame
