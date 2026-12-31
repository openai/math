module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.ActionA.Cyl
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Action on a bench's heart

When the passive action is available on the whole heart, compatibly
with active whiskering on wire morphisms. In particular we get cylinders
on the whole heart.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye

open scoped Ac

variable {B : Bench} {H : Heart}

/-- Powered observation structure. -/
structure Power (e : B.Eye H) where
  T : ActionA H.C B.N
  scales (X) : (T.right X).Scales (B.rank X)
  m : (ActionA.regular B.N).ModData T e.eval
  wr {X Y : B.N} (f : Mor (e.eval X) (e.eval Y)) (Z : B.N) :
    (T.right Z).map f ≫ₐ (m.move Y Z).hom = (m.move X Z).hom ≫ₐ e.active.wr f Z

namespace Power

variable {e : B.Eye H} (w : e.Power) {X Y : B.N} (Z : B.N)

def move (X Z : B.N) : IsoA ((w.T.right Z) (e.eval X)) (e.eval (X ⊗ₒ Z)) :=
  w.m.move X Z

def cyl (P : Sb (e.eval X)) : Sb (e.eval (X ⊗ₒ Z)) :=
  w.m.promote.cyl Z P

theorem wr_eq (f : Mor (e.eval X) (e.eval Y)) (Z : B.N) :
    (w.T.right Z).map f ≫ₐ (w.move Y Z).hom = (w.move X Z).hom ≫ₐ e.active.wr f Z :=
  w.wr ..

theorem cyl_def (P : Sb (e.eval X)) :
    w.cyl Z P = (w.move X Z).hom.push ((w.T.right Z).sub P) := rfl

@[simp] theorem cyl_top : w.cyl Z (⊤ : Sb (e.eval X)) = ⊤ := w.m.promote.cyl_top Z

@[simp] theorem cyl_bot : w.cyl Z (⊥ : Sb (e.eval X)) = ⊥ := w.m.promote.cyl_bot Z

theorem cyl_sup (P Q : Sb (e.eval X)) : w.cyl Z (P ⊔ Q) = w.cyl Z P ⊔ w.cyl Z Q :=
  w.m.promote.cyl_sup (w.scales Z).exact P Q

theorem cyl_inf (P Q : Sb (e.eval X)) : w.cyl Z (P ⊓ Q) = w.cyl Z P ⊓ w.cyl Z Q :=
  w.m.promote.cyl_inf (w.scales Z).exact P Q

theorem cyl_push (f : Mor (e.eval X) (e.eval Y)) (P : Sb (e.eval X)) :
    w.cyl Z (f.push P) = (e.active.wr f Z).push (w.cyl Z P) := by
  rw [cyl_def, cyl_def, (w.scales Z).exact.sub_push, ← Mor.seq_push, wr_eq, Mor.seq_push]

theorem cyl_pull (f : Mor (e.eval X) (e.eval Y)) (Q : Sb (e.eval Y)) :
    w.cyl Z (f.pull Q) = (e.active.wr f Z).pull (w.cyl Z Q) := by
  apply (w.move X Z).hom_epic.pull_injective
  rw [cyl_def, cyl_def, (w.move X Z).hom_monic.pull_push, (w.scales Z).exact.sub_pull,
    ← Mor.seq_pull, ← wr_eq, Mor.seq_pull, (w.move Y Z).hom_monic.pull_push]

theorem cyl_sz (P : Sb (e.eval X)) :
    (len H.C).sb (w.cyl Z P) = (len H.C).sb P * B.rank Z := by
  rw [cyl_def, (len _).sb_push_monic (w.move X Z).hom_monic, (w.scales Z).sb_mul, mul_comm]

theorem cyl_nat {Y Z : B.N} (g : Mor Y Z) (P : Sb (e.eval X)) :
    (e.eval.map (X ◁ₐ g)).push (w.cyl Y P) ≤ w.cyl Z P :=
  w.m.promote.cyl_nat g P

theorem cyl_assoc (Y Z : B.N) (P : Sb (e.eval X)) :
    (e.eval.map (tAssoc X Y Z).hom).push (w.cyl Z (w.cyl Y P)) = w.cyl (Y ⊗ₒ Z) P :=
  w.m.promote.cyl_assoc (w.scales Y).exact (w.scales Z).exact P

theorem cyl_unit (P : Sb (e.eval X)) :
    (e.eval.map (tRUnit X).hom).push (w.cyl _ P) = P :=
  w.m.promote.cyl_unit P

end Power
end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye
