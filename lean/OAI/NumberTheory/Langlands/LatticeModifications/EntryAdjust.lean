module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Restock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Adjusting records stations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply PIT Filter
variable {I : Type} {U : UFrame I} {S : Theme I}

theorem PIT.Station.refills_steps {s : Station I}
    (stock : WellStocked s.U s.K s.F)
    (start : ∀ᶠ i in s.U.f, ∀ Y : Tokens, Y.Steps → s.starts i Y)
    (trim : ∀ Y, RoleSpare s.U Y → s.trim Y) :
    s.Refills := by
  intro w h p A a
  obtain ⟨l,o⟩ := stock.has_opening
  have roles : ManyRoles s.U (fun _ => Set.univ) :=
    ⟨0,Eventually.of_forall fun _ n => ⟨n,trivial,le_rfl,le_rfl⟩⟩
  obtain ⟨j,d,m⟩ := o.fresh roles a
  obtain ⟨u,y⟩ := d.bar (Wallet.const o.1 (x:=0) fun _ _ => rfl)
    (Wallet.const o.1 h) (.of_forall fun _ => le_rfl) (.of_forall fun _ => p)
  have spare := u.spare.roleSpare
  refine ⟨_,spare,⟨u.toAllowed,?_,trim _ spare,?_⟩,?_⟩
  · exact start.mono fun _ h => ⟨Lane.bar_steps.plain,h _ Lane.bar_steps⟩
  · exact y.mono fun _ h => h.2.trans (sub_zero _)
  filter_upwards [m,y,o.2,d.role.le] with i dis b o k
  exact ⟨Finset.disjoint_of_subset_right b.1 dis,fun n _ h _ =>
    o.before k b.1 Lane.bar_steps.unmarked n h⟩

theorem Theme.Records.adjusted {x : S.Records} {F : Face} {d : Deck U} (h : x.decks d F) :
    (x.station U F).Adjusted where
  stock := h.wellStocked
  pad := le_rfl
  trim _ := id
  refills := PIT.Station.refills_struck h.daybreak (by exact show 3 < 5 by decide)
    (.of_forall fun _ _ => id) (fun _ => id)

end OAI.NumberTheory.Langlands.LatticeModifications
