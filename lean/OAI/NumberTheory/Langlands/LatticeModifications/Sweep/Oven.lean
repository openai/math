module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kindle
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Taut

/-!
# Pays at an ignition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe
variable [PricingAPI] {X : Dial} {F G : Enh X.C X.C}

/-- At a single assay tolerance and height cutoff. Whenever the
kinematic clutch is satisfied, this test honors gate requests and
reads the step value (for all wages on the payroll). A user not
caring about the step value can specify an empty payroll. -/
def Oven (d : ℕ) (α : F ⟶ G) (r ε y : ℝ)
    (home : Set X.C.Obj) (payroll : Set (X.C.Obj → ℂ)) : Prop :=
  ∀ a b z u k η m, 0 < r → a ≤ ε → |b| ≤ ε →
    Meter.Clutches m X X G.h.obj a b r →
    let q : Spark := ⟨d,z,u,m,k,η,ε,y⟩
    (q.Works → (GateStock.task home ((underlying _ _).map α) r).Has z u k η) ∧
    ∀ χ ∈ payroll, ∀ v, Flash.Return X q home χ v (r • χ (G.h.obj v))

def publish (d : ℕ) (m : Meter) (y : ℚ → ℝ) : Bulletin :=
  ⟨fun s z b k η ε => Spark.Works ⟨d,z,b,m,k,η,ε,y s⟩⟩

lemma publish_ample [PinionAPI] (d : ℕ) {m : Meter} (ok : m.OK) (y : ℚ → ℝ) :
    (publish d m y).Ample := by
  intro s z b
  obtain ⟨k,g,e⟩ := Spark.obtain d z b
  refine ⟨k,g,fun η pos => ?_⟩
  obtain ⟨ε,h⟩ := e m ok η pos (y s)
  exact ⟨ε,h.pos,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
