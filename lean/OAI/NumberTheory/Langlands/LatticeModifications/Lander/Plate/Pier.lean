module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Round

/-!
# Exact year dock

This condition does not involve eras. A later file supplies it from a tour
or a unit trip using rounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Supply Filter Costume Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}

namespace Plate

variable (P : Plate l E s)

/-- A year dock with exact views of the target cuts, using source tray. -/
def Pier {s' : Script} (x : Costume E s') (v : x.View) (a : s'.Record)
    (V : UFrame J) (e : J → ℝ) (n : J → s.Record) : Prop :=
  ∃ (D : Mirror.Depot (x.socket v).palet) (_ : D.Ready)
    (M : Mirror.Press D x.wire V
      (fun j => (P.win.locker (e j)).gear) (fun _ => P.actor.wire)),
    ∀ A, A ⊆ a.tray.badges →
      M.View _ ((x.socket v).palet.comap ((x.chart a).π A) ⊥)
        (fun j => (P.win.locker (e j)).c.comap
          ((P.actor.chart {(n j) with tray := a.tray}).π A) ⊥)

structure Docks : Prop where
  refl {J : Type} (j : J) (e : J → ℝ) (n : J → s.Record) :
    (n j).Sound → P.Pier P.actor (P.win.view (e j)) (n j) ⟨pure j⟩ e n
  tour {s' : Script} {J : Type} {x : Costume E s'} {v : x.View}
      {e : J → ℝ} (g : x.Tour v (P.actors J) (P.views e))
      {V : UFrame J} {a : s'.Record} {n} :
    x.Ready → g.Permit V → g.Admits V a n → P.Pier x v a V e n

end Plate
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
