module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Wage
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry

/-!
# Unary slot qualification

* Appointment P is viable.
* Select unary face and caliber, painting this stage.
* Need the palette to supply panel-axis lifts for reading wages by Reception.
  This hypothesis, `CoversPanel`, not needed to activate.
* At a Site (pantry), need purchased pulse as well (not built into `Brief`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush _root_.Filter Moray Filigree

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}]
  {W : Palace S}


namespace Pulp

variable (P : Pulp W) {g : Rise P.l Unit} (z : g.Tags) (G : Face) (j : ℕ)
  {d : Diadem g} (k : Crown d) (c : Census)

structure Brief : Prop where
  viable : P.Viable
  sub : G ⊆ P.face
  ordinary : g.Ordinary
  slots : G.slots = {j}
  quake : P.t.venue.quake j = g.solo z
  cut : Cutglass d
  fits : d.Fits z
  accept : c.accept k

def CoversPanel : Prop :=
  ∃ B, ∀ p, ∃ x, S.clock.span (S.clock.bleed (P.t.sched.paint G x)) = Pi.single p 1 ∧
    ∀ a, |x a| ≤ B

variable {P z G j k c}

lemma Brief.ne (e : P.Brief z G j k c) : G.Nonempty := by
  have h : G.slots.Nonempty := by simp [e.slots]
  simpa [Face.slots] using h

lemma Brief.fit (e : P.Brief z G j k c) : P.t.Fits G :=
  e.viable.fits.mono e.sub

omit [VelocityKit] in
lemma CoversPanel.basis (z : g.Tags) (h : P.CoversPanel G) :
    ∃ B, (P.gauge z G).Basis B :=
  h.imp fun _ h => (g.solo z).dial_basis _ h

lemma Brief.valid (e : P.Brief z G j k c) (h : P.CoversPanel G) :
    (P.gauge z G).Valid :=
  let ⟨_, b⟩ := h.basis z
  (g.solo z).dial_valid _ (e.ordinary ()) e.ne
    (FieldSetup.Scope.Quake.Table.brackets e.slots e.fit.legal e.quake) b

omit [VelocityKit] in
lemma CoversPanel.surj (z : g.Tags) (h : P.CoversPanel G) :
    Function.Surjective (P.gauge z G).width :=
  let ⟨_, b⟩ := h.basis z
  b.surjective

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
