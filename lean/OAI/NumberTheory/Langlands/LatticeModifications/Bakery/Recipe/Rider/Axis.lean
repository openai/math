module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Recipe.Today
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Team

/-!
# Earnings on one axis of a rider
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

namespace Recipe

open Filter
variable {q : Annual s p O H} {r : Recipe q D} {h : Heading D ι}

open Cube

namespace Rider

variable {ρ : Type} {P : Orchard ρ} {R : P.Road O} {e : P.Note}
    {w : Qty} {b : D}
    {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M}
    {f : ∀ j, StepOp (Y j) E}
    (ept : r.Rider R e w b f)
    (g : r.Valid h) (v : q.Ready) (t : Mild s) (team : Team s w Y)
    {x : Qty} {a : D}

include ept g v t team

lemma pay [WageKit] (z : r.zone x a) (j : Fin n) (k) :
    OrdPay s x (r.duo.cut a k) (r.duo.cut (a+b) k) (f j) := by
  intro A m hm fit
  have hw := hm.merge t.union ((team.walks t).each j) fit
  have z' := ept.raises _ _ z
  obtain ⟨_, play, voucher⟩ := ept.play
  have post := g.post z' hw
  rw [map_add] at post
  have carry := (WageKit.ledger v).carriage play j _ _ (voucher j).earns _ _ _ _
    (g.post z hm) post ⟨fit,Eventually.of_forall fun _ => rfl⟩
  rw [ept.fee] at carry
  have u := g.due v z' k
  rw [due_add] at u
  change Ble s p m _ (fun i => (q.plate (r.aperture (a+b)) (r.due (a+b) k)).wr i _ _)
  rw [map_add,due_add]
  exact carry _ (g.due v z k) u

end Rider

end Recipe

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
