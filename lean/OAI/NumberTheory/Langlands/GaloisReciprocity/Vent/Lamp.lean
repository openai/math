module

public import OAI.NumberTheory.Langlands.BlochKato.Assay.Criterion

/-!
# Single-script assay

Deterministic plan with just a relative thermal script. No tilts or
remote rig. Vary the whole register; along this chart we have negligible
free slope and Euclidean tangent (`Flat`). Require **saturation** of
the phase gradients.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vent

open BlochKato Assay Lab EN _root_.MeasureTheory Filter TimeGroup
open scoped Topology RealInnerProductSpace

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G} {E : Engine B} {A : Lab finiteKit}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Data at one stage of a single-script assay. -/
structure Lamp (E : Engine B) (A : Lab finiteKit) (V : Type) where
  script : Script B.D A
  glow : TimeGroup G → V
  point : V → State E.X A


namespace Lamp

open Analysis.Langlands

variable (L : Lamp E A V)

def chart : Assay.Chart E.X A V :=
  { Y := finiteKit.unit
    Z := A
    e := .unitProd _
    y := 0
    z := L.point }

def pad : Pad E.remote A (fun _ => .unit) :=
  ⟨L.script, fun _ _ => 0, 0⟩

def pay := E.pay ⟨L.script, 0⟩

def log : Logbook G (fun _ => .unit) V :=
  ⟨L.glow, fun _ _ _ _ => 0⟩

def J := E.Jrel L.script

structure Valid (S : Scene) (C : ℝ) : Prop where
  sound : E.Sound
  valid : L.script.Valid
  only : L.script.relOnly = L.script
  band z : z ∉ S.band G → L.script.rel z = 0 ∧ L.glow z = 0
  sat z : dist ((L.script.rel z).state E.X) 0 = ‖L.glow z‖
  bound z : ‖L.glow z‖ ≤ C

/-- Potential from an age sensor. -/
def earning (x : V) (f : Age G) :=
  L.log.spectral B f x - B.score.Q f

end Lamp
end

variable {I V : Type} {G : I → Type}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : UFrame I} {E : ∀ i, Engine (B i)}
    {L : ∀ i, Lamp (E i) (A i) V}

variable (U L)

/-- Hypotheses across the stages. -/
structure Shaped (S : Scene) : Prop where
  valid : ∃ C, ∀ᶠ i in U.f, (L i).Valid S C
  flat : Flat U E (fun i => (L i).chart)
  rates : U.Rates (fun i => kappa (G i))
    (fun x i z => (L i).J ((L i).point x) z - (L i).J ((L i).point 0) z)
    (fun i => (L i).glow)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vent
