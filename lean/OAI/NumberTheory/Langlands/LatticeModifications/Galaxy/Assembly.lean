module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glee.Boa
public import OAI.NumberTheory.Langlands.LatticeModifications.Conference
public import OAI.NumberTheory.Langlands.LatticeModifications.Fare
import OAI.NumberTheory.Langlands.LatticeModifications.Descent

/-!
# Assemble sparse occupation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray Anther KH Filter
open scoped _root_.Topology
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
variable [HaveSun] [Wires.ExtensionKit.{0,0}] {W : Palace S}
variable {p : Pulp W} {g : Rise p.l Unit} {E : WireSys W.bg.N}
  {e : E.Emb p.out.sys}
variable {P : Pantry g} {D : Daylight S} {r : Reservoir}
  {K : Set S.clock.Color} {f : Face} {j : ℕ} {v : S.FanMap}

namespace Galaxy
open Legation

variable [Diplomatic W] [Congress W] [Serre.Available.{0}]
  {c : Census}

private lemma fare (G : Galaxy p.seat.sys E)
    (carousel : Carousel W D)
    (fuel : Moray.Fuel D r c p.out p.l)
    (viable : p.Viable) (sub : f ⊆ p.face)
    (gate : P.Gate r K p.t f j)
    (comm : e.comp G.inc = p.turn)
    {N : Type} {s : Coffer g N} {ρ : N × Lift → W.bg.Opals S E}
    (h : P.Stock D K p.t f j v e s ρ)
    {a : ℚ} (ha : a ∈ Set.Ioo 0 (P.rate D K)) (q) :
    Fair f a (price p.t (collect (G.orbit ρ) q)) := by
  obtain ⟨k,_⟩ := G.whole
  refine carousel (P := G.twisted e k) (G.orbit ρ)
    (G.viable viable comm k) sub gate.slots ha ?_ q
  intro z
  exact ⟨(G.twisted e z.1).turn,
    G.viable viable comm z.1,
    G.horn fuel viable.toFits sub gate h z⟩

lemma clear (G : Galaxy p.seat.sys E)
    [p.seat.sys.Attained]
    (carousel : Carousel W D)
    (wind : Wind p.out p.l D r)
    (fuel : Moray.Fuel D r c p.out p.l)
    (viable : p.Viable) (sub : f ⊆ p.face)
    (smell : Fragrant P D K p.t f j v p.turn)
    (comm : e.comp G.inc = p.turn)
    (gum : P.Gum D K p.t f j v e)
    {R} (ready : P.Clear D r K p.t f j v (get e R)) :
    p.Punch D r P K f j v (G.holo R) := by
  refine G.descend_of_fares wind gum ready comm smell ?_
  intro N s ρ h a ha q
  exact G.fare carousel fuel viable sub ready.toGate comm h ha q

theorem glee
    (carousel : Carousel W D)
    (wind : ∀ A : Donor W, Wind A.out A.l D r)
    (port : Port W D r c) :
    Glee W D r := by
  constructor
  · intro p _ g P K f j v viable sub gate smell E G e comm gum
    have pier := port p.toDonor
    obtain ⟨R,h⟩ := gum.draw.serve gate pier.ignition.fuel pier.lens
    exact ⟨_,G.clear carousel (wind _) pier.ignition.fuel viable sub smell comm gum h⟩
  · intro p _ g P K f j v viable sub _ smell E G e comm gum R
    exact G.clear carousel (wind _) (port _).ignition.fuel viable sub smell comm gum

end Galaxy
end OAI.NumberTheory.Langlands.LatticeModifications
