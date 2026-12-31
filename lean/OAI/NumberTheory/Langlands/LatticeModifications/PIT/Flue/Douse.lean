module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Flue.Oxide
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Calm
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive

/-! Trim exposure. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac Topology
open Filter Supply ArithmeticShtukas.Sparks

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {m : I → Marker}

open ArithmeticShtukas Insert
namespace Flue

variable {A Z Y : I → Tokens} {z : Qty}

structure Watered (s : Station I) (p : Lamps M) (m : I → Marker)
    (g : Logs M Y) : Prop where
  red : Red s g
  drought : (tariff s p m).Fits (fun _ => ⊤) (fun i => ((p i).eval.map (g i).p).range)

lemma wet_patient (floor : unitFloor s p) (a : Aboard s p)
    {g : Logs M Y} (w : Watered s p m g) :
    ∃ k : Coins M Y, (∀ᶠ i in s.U.f, Exposes (k i) (g i).ray) ∧ Patient s p m k := by
  obtain ⟨k,e⟩ := s.U.eventually_exists.mp (w.red.mono fun _ h => h.expose)
  refine ⟨k,e,patient_of_trim floor (fun i => (a.full i).toGood) (fun i => (g i).p)
    (e.mp (w.red.mono fun _ h _ => h.turned ‹_›)) ?_⟩
  have v := Ble.minute w.drought
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
    (fun i => div_nonneg ((p i).ν_nonneg _) ((s.s i).unit_pos _).le)
  intro i
  exact le_of_eq (congrArg (· / _) ((p i).gap_top _).symm)

variable {B : ℕ → I → Tokens} {mark : ℕ → I → Marker}
variable (floor : unitFloor s p) (a : Aboard s p)
include floor a

lemma wet_surge
    (small : ∀ d > 0, ∀ᶠ n in atTop, Pool s (mark n) (B n) d)
    {g : ∀ n, Logs M (B n)}
    (wet : ∀ n, Watered s p (mark n) (g n)) :
    ∃ k : ∀ n, Coins M (B n), (∀ n, ∀ᶠ i in s.U.f, Exposes (k n i) (g n i).ray) ∧
      Surge s p k := by
  choose k e t using fun n => wet_patient floor a (wet n)
  exact ⟨k,e,a.calm.patient small (.of_forall t)⟩

lemma wet_live [s.U.CI]
    (small : ∀ d > 0, ∀ᶠ n in atTop, Pool s (mark n) (B n) d)
    {g : ∀ n, Logs M (B n)}
    (wet : ∀ n, Watered s p (mark n) (g n)) :
    Sluggish s.U (fun r =>
      Red s (fun i => g (r i) i) ∧ Live s p (fun i => g (r i) i)) := by
  obtain ⟨k,e,z⟩ := wet_surge floor a small wet
  apply ((annual fun n => (wet n).red).and ((annual e).and z.vacant)).mono
  rintro r _ ⟨v,b,h⟩
  exact ⟨v,_,b,h⟩

end Flue
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
