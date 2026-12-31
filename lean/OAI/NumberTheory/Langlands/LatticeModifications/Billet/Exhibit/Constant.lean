module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Static
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Procure

/-!
Static stock procurement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {R : Type}

namespace Exhibit

open Gild

variable {L : Lineup W R} {m} {e : Exhibit L m} {b : e.Tokens}

omit [VelocityKit] [Serre.Available]

-- As in procure, but with canonical choice.
theorem constant {r} (fare : ∀ d, Fare (L.g d))
    (good : e.Good) (fund : e.Fundable r b) :
    (∀ d, (e.salon b e.stockpile d).Stock r) ∧ ∀ v, e.Parcel b e.stockpile v := by
  let Y := e.stockpile
  have chosen (d) : (Y d).Finite ∧ ∀ o t,
      (jewelGem (L.g d) (L.center m d) e.s (e.map d) (e.mask d) t).Cut
        ((markedLounge (L.g d) (L.center m d) o e.s (e.map d) (e.mask d)).toll t) (Y d) :=
    Classical.epsilon_spec ((fare d).jewel (L.center m d) e.s (e.map d) (e.mask d) good.proper)
  let f d v := jewelGem (L.g d) (L.center m d) e.s (e.map d) (e.mask d) v
  have ok (d v) : (f d v).Cut ((e.salon b Y d).L.toll v) (Y d) := by
    unfold Salon.L
    rw [show (e.salon b Y d).W = _ from good.window d (b d) (Y d)]
    exact (chosen d).2 _ v
  refine ⟨?_, ?_⟩
  · intro d
    obtain ⟨X,x⟩ := fund d
    apply restock x ((chosen d).1)
    exact fun v => ⟨_,inferInstance,f d v, ok d v⟩
  · intro v
    let P : Fin v.n × (e.s.I → ℤ) → Prop :=
      fun x => (v.mask x.1).carrier.Nonempty
    refine ⟨{x // P x},?_,fun d => liveGem (f d v) P, ?_,?_⟩
    · infer_instance
    · intro d
      change (liveGem _ _).Cut ((e.salon b Y d).L.toll v)
        (((e.request d).salon (b d) (Y d)).Y)
      rw [stock_Y]
      apply live_cut _ _ (ok d v)
      rintro p ⟨_,δ,hδ,_⟩
      exact ⟨δ,hδ⟩
    · intro p
      exact ⟨p.val.1,p.property,p.val.2,fun _ => ⟨rfl,rfl⟩⟩

end Exhibit

end OAI.NumberTheory.Langlands.LatticeModifications.Billet
