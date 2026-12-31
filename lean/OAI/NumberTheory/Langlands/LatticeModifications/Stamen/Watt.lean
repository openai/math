module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Yard
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic

/-! Transmitted slit length in module-arc coordinates. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen

open scoped Ac

section
variable {C N : Ac} [Tensor N] (T : ActionA C N)
    (v : C) {D Y E : N}

def circuit (g : Mor D (Y ⊗ₒ E)) :
    Mor (T v D) (T (T v Y) E) :=
  T.map (aid v) g ≫ₐ (T.assoc ..).inv

variable {v} [Abel C] [Measured C]

def current (g : Mor D (Y ⊗ₒ E)) (J : Sb v) (K : Sb (T v Y)) : ℝ :=
  gap ((circuit T v g).push ((T.right D).sub J)) ((T.right E).sub K)

end

variable {B : Bench} {H : Heart} {e : B.Eye H} (w : e.Power)
    (X : B.N) {Y D E : B.N} (g : Mor D (Y ⊗ₒ E))

private lemma ma :
    (w.T.assoc (e.eval X) Y E).inv ≫ₐ
        (w.T.right E).map (w.move X Y).hom ≫ₐ (w.move (X ⊗ₒ Y) E).hom =
      (w.move X (Y ⊗ₒ E)).hom ≫ₐ e.eval.map (tAssoc X Y E).inv := by
  apply (e.eval.iso (tAssoc X Y E)).hom_monic.cancel.mp
  simp only [Mor.seq_assoc, AF.iso_hom, ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.seq_aid]
  have h : (w.T.right E).map (w.move X Y).hom ≫ₐ (w.move (X ⊗ₒ Y) E).hom ≫ₐ
      e.eval.map (tAssoc X Y E).hom =
      (w.T.assoc _ _ _).hom ≫ₐ (w.move X (Y ⊗ₒ E)).hom := w.m.assoc ..
  rw [h, IsoA.inv_hom_seq]

lemma circuit_move :
    circuit w.T (e.eval X) g ≫ₐ
        (w.T.right E).map (w.move X Y).hom ≫ₐ (w.move (X ⊗ₒ Y) E).hom =
      (w.move X D).hom ≫ₐ e.eval.map (arc X g) := by
  have h : w.T.map (aid (e.eval X)) g ≫ₐ (w.move X (Y ⊗ₒ E)).hom =
      (w.move X D).hom ≫ₐ e.eval.map (X ◁ₐ g) := by
    rw [← e.eval.map_aid]
    exact w.m.natural _ _
  rw [circuit, arc, Mor.seq_assoc, ma,
    ← Mor.seq_assoc, h, Mor.seq_assoc, ← AF.map_seq]

variable {X} {s : Source H}

lemma current_move (hs : Stable w s) (K : Sb (e.eval (X ⊗ₒ Y))) :
    current w.T g (slit e s X) ((w.move X Y).hom.pull K) = yard w s g K := by
  rw [current, (w.scales E).exact.sub_pull, Mor.gap_gc, ← Mor.seq_pull,
    ← (w.move (X ⊗ₒ Y) E).hom_monic.pull_push ((w.T.right E).sub K),
    ← Mor.seq_pull, Mor.seq_assoc, circuit_move, Mor.seq_pull, ← Mor.gap_gc,
    ← w.cyl_def, ← w.cyl_def, hs]
  rfl


end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
