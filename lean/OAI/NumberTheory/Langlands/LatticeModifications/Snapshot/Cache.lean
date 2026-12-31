module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.Spangle
public import OAI.NumberTheory.Langlands.LatticeModifications.Locker.Plain

/-!
# Marker cache via an integral chart

For Pair deployment (single-donor). Variant of local marker issue,
when the chart is by base change (e.g., from one over the integers
of the splitter at this place). We can choose the cache to support
gem sensing on that original chart.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Snapshot

open Filigree Wall Moray Gild

variable
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit} {r : Reservoir}
  {c : (g.shape g.base).Center} {A : Type} [CommRing A]
  {s : c.Charts A} {z : c.Quill} {q : c.Ink}

theorem cache (fare : Gild.Fare g) (hp : s.Proper)
    (f : A →+* WittVector p.val l.ground.k)
    (j : c.Jamboree z (s.baseChange f) q)
    {Y₀} (stock : (Salon.marker j Y₀).Stock r) :
    ∃ Y, (Salon.marker j Y).Stock r ∧
      ∀ t, (jewelGem g c s ((Locker.paint l.field).comp f) 1 t).Cut
        ((Salon.marker j Y).L.toll t) Y := by
  let i := Locker.paint l.field
  obtain ⟨Y, fin, cut⟩ := fare.jewel c s (i.comp f) 1 hp
  have e : (Salon.marker j Y).L = markedLounge g c j.flare.toBrocade s (i.comp f) 1 :=
    congrArg _ (c.showplace_baseChange (stage g) _ (stageBeta g) s f i 1)
  refine ⟨Y, ⟨stock.mist, ?_, stock.tour⟩, by rw [e]; exact cut _⟩
  have admits : (Salon.marker j Y).L.Admits Y := by rw [e]; exact jewel_admits (cut _)
  exact { stock.valid with finite := fin, admits := admits }

end OAI.NumberTheory.Langlands.LatticeModifications.Snapshot
