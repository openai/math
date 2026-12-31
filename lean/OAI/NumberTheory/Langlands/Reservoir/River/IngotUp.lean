module

public import OAI.NumberTheory.Langlands.Reservoir.River.Ingot
import OAI.NumberTheory.Langlands.Reservoir.ReservoirFlask

/-!
# Ingot comparison with raw eye
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Reservoir.River

open _root_.CategoryTheory LatticeModifications DG Bench

variable {I : Type} (R : River I) (U : UFrame I) (w : Width)
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
variable [Db.Law] [U.CI] [BUP.Law]

abbrev rawEyeUp : (R.eye U w).E ⥤ (D U R.P w).Obj := Db.stepUp U (ap R.P w)

theorem eye_ingot :
    ∃ e : ∀ A, (cmp U R.P w).h.obj (full U R.P w (R.ingot A)) ≅
      (R.rawEyeUp U w).obj ((R.eye U w).see A),
    ∀ A B (f : Thread.Arr A B),
      (cmp U R.P w).h.map
          (fullMap U R.P w (R.ingot A) (R.ingot B) (R.ingotMap f)) ≫ (e B).hom =
        (e A).hom ≫ (R.rawEyeUp U w).map ((R.eye U w).arr f).cat :=
  ⟨fun A => flaskIso U R.P w le_rfl (R.ingot A),
    fun A B f => flask_natural U R.P w le_rfl (R.ingot A) (R.ingot B) (R.ingotMap f)⟩

end OAI.NumberTheory.Langlands.Reservoir.River
