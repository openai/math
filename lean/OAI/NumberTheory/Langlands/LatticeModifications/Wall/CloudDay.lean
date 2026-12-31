module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ActualHasse
public import OAI.NumberTheory.Langlands.LatticeModifications.NimbusLift

/-!
# Compatibility of actual loci with plaque enlargement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {R : Roster} {S : Shape R} {D : Setting R}

abbrev Setting.Cloud.onScreen (w : D.Cloud) (O : Screen D S) : Screen w.setting S :=
  ⟨O.toLayer, O.reading.upstairs w⟩

namespace Clasp

section
variable (c : Clasp S) (O : Screen D S) (w : D.Cloud)
  (e : (O.level : ℕ∞) ≤ c.l) (d : D.D)

lemma actual_upstairs (P y i) :
    c.Actual (w.onScreen O) e d P y i ↔ c.Actual O e d P y i :=
  ⟨fun a => ⟨a.low,a.rel,a.pick⟩, fun a => ⟨a.low,a.rel,a.pick⟩⟩

lemma actualLocus_upstairs :
    c.actualLocus (w.onScreen O) e d = c.actualLocus O e d := by
  simp only [actualLocus, actual_upstairs]

lemma actualStratum_upstairs (B) :
    c.actualStratum (w.onScreen O) e B d = c.actualStratum O e B d := by
  simp only [actualStratum, actual_upstairs]

end

lemma passesActual_upstairs {A : Ordnance S} (X : A.Rig) (w : A.D.Cloud)
    (c : Clasp S) (e : (X.O.level : ℕ∞) ≤ c.l) (s B L d) :
    c.PassesActual (X.upstairs w) e s B L d ↔ c.PassesActual X e s B L d := by
  unfold PassesActual
  have l : c.actualLocus (X.upstairs w).screen e = c.actualLocus X.screen e :=
    funext (c.actualLocus_upstairs X.screen w e)
  have t : c.actualStratum (X.upstairs w).screen e B d = c.actualStratum X.screen e B d :=
    c.actualStratum_upstairs X.screen w e d B
  rw [l,t]
  rfl

end Clasp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
