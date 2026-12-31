module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Color

/-!
# Printing with the price card on a deposited run
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander
open Costume Emission Custodian Supply Filter
open scoped Ac

variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {T : Theme I}
  {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {D : Deck U} {q : Fuel} {s : I → Schedule c}

namespace Run

variable (a : Run E T) {m : T.Records}

lemma printing [PrintedKit] {A : T.Patch} (fuel : A.Fueled U q s)
    (d : Deposited D q s) (v : D.Valid) (ok : A.OK D m)
    (r : ∀ᶠ i in U.f, (a.actor i).Ready) (g) :
    Printing (m.station U g) D (fun i => q.rates (s i) (D.tray i)) (a.books m) := by
  refine {
    valid := v
    kit := ok.tray.mono fun _ => congrArg Tray.kit
    sorted := d.aligned.mono fun _ h => h.sorted
    scale := (card_match fuel ok).mono fun _ h t l n k b => h t l ⟨n,k,b⟩
    written := ?_ }
  change ∀ᶠ i in U.f, Written (D.tray i) _ ((a.actor i).gear (m i))
  filter_upwards [ok.tray,ok.sound v,r] with i t sound ready
  rw [← t]
  exact PrintedKit.written ready _ sound


end Run

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {f : Face}

lemma Deposited.of_season [SprintKit] {T : I → Terrain l y} (pos : 0 < q.d)
    (w : Terrain.Season.In f T D.epoch) (d : D.Under f) :
    Deposited D q (fun i => (T i).sched) := by
  apply of_hues pos d.valid
  filter_upwards [w,d.race_on] with i wi on
  obtain ⟨_,_,lim⟩ := wi.limit
  exact (lim.valid on.2).s.hues

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
