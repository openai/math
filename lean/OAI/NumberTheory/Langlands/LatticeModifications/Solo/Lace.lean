module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Bias

/-!
# Nominal quiet at eligible unary faces

A horizontal class relation on any rig (EPicR)
annuls derivative on the **whole** bare venue.
Panel Width vanishing implies such a relation; if all panels have
positive dimension, conversely (`Epoch.hrz_injective`). Not claiming a criterion exhausting
all Quiet. Does not address comparison through *changing* nominal axes
(e.g. an ultralimit across different appointments).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S}

namespace Pulp

variable (P : Pulp W) {g : Rise P.l Unit} (z : g.Tags) (G : Face) (d : Diadem g)

omit [VelocityKit] in
lemma gauge_width (u) (i : (g.shape g.base).Panel) :
    (P.gauge z G).width u i =
      P.panels G u ((g.solo z).ray (g.solo_sound z) i) :=
  (g.solo z).dial_width _ _ _ _ _

omit [VelocityKit] in
lemma gauge_width_zero (u) :
    (P.gauge z G).width u = 0 ↔ P.panels G u = 0 := by
  constructor
  · intro h
    funext j
    obtain ⟨i,rfl⟩ := ((g.solo z).ray (g.solo_sound z)).surjective j
    rw [← gauge_width, h]
    rfl
  · intro h
    funext i
    rw [gauge_width, h]
    rfl

/-- A credential for silence about horizontal widths. -/
structure Subdued (x : Lab.Venue G.cone) : Prop where
  staffed : x.Staffed
  silent (X : d.A.Rig) {u} :
    X.farm.hrz ((P.gauge z G).width u) = 0 → x.P.Silent u

variable {P z G d}

omit [VelocityKit] in
lemma Subdued.nominal {x : Lab.Venue G.cone}
    (k : Crown d) (h : P.Subdued z G d x) : x.P.Nominal (P.panels G) := by
  obtain ⟨X,-⟩ := k.nonempty
  intro u hu
  exact h.silent X (by rw [(P.gauge_width_zero z G u).mpr hu, map_zero])

end Pulp

variable [Serre.Available.{0}] [Reamp.{0}]

structure Lace (W : Palace S) [W.Installed] (c : Census) : Prop where
  width {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
      {k : Crown d} {G : Face} {j : ℕ} (E : P.Brief z G j k c)
      (mode : Seal.Mode) {H} (h : 1 ≤ H) {e : Deck frame} {m} (act : P.ActDeck G e m (fun _ => H)) :
    P.Subdued z G d (((P.film P.pol).years (fun _ => H)).venue frame mode G m)
  rank {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
      {k : Crown d} {G : Face} {j : ℕ} (E : P.Brief z G j k c)
      (mode : Seal.Mode) {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w}
      (far : b.Far w) {i : P.SeatPad U} (fit : (P.patch I).Fits ⊤ G P.face i) :
    P.Subdued z G d ((P.seat.years I).venue U mode G i.data)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
