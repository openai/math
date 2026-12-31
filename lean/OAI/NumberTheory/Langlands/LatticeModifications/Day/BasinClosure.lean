module

public import OAI.NumberTheory.Langlands.LatticeModifications.Basin.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Basin.Vista
import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit.Coastal.Beacon
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.OutlookClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.DaisleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.StormClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Dresser.DresserClosure
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Horizontal licenses at high locks
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

theorem basin [DayKit] [Reamp.{0}] :
    ∀ᶠ t in daytime, Basin.Basin t.W t.d := by
  have := Couture.Dresser.proved
  filter_upwards [daisle, insurance] with t ordinary k
  constructor
  · intro T _ _ _ _ I _ z s ready le star
    have same (J : Type) [Nonempty J] (z : Basin.Table t.W T J)
        (ready : ∀ i, s.Ready (z.entry i).l)
        (high : z.level.H ≤ (Dusk.gal t.W T).H) (stellar : z.watch.Stellar) :
        Basin.Endpoint (z.walk s ready) s.J t.d := by
      refine z.endpoint s ready high (Twilight.outlook stellar) ordinary k ?_
      intro m e coast h X short
      obtain ⟨i⟩ := ‹Nonempty J›
      exact coast.bright high stellar (ready i).ordinary s.J short
    refine ⟨same I z ready le star, ?_⟩
    intro J _ f
    exact same J ⟨z.watch, z.entry ∘ f, z.level, z.dress⟩ (fun j => ready (f j)) le star
  · intro T _ _ a d L
    exact Basin.hasDress a d L

end OAI.NumberTheory.Langlands.LatticeModifications.Day
