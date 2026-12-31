module

public import OAI.NumberTheory.Langlands.LatticeModifications.PlainDeck
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic

/-!
# Stock and exterior
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Filter PIT Supply

variable {I : Type} {U : UFrame I}

theorem Supply.ManyRoles.superset {x y : Roles I} (h : ManyRoles U x)
    (le : ∀ᶠ i in U.f, x i ⊆ y i) : ManyRoles U y := by
  obtain ⟨k,e⟩ := h
  refine ⟨k,?_⟩
  filter_upwards [e,le] with i p le
  intro n
  obtain ⟨j,m,h⟩ := p n
  exact ⟨_,le m,h⟩

namespace Theme.Scenery

variable {T : Theme I} {s : T.Scenery} {x : T.Records} {d : Deck U} {F : Face}
variable {g : Guard (s.machine x)}

theorem Valid.wharf_basic (h : s.Valid U) (dx : x.decks d F)
    (guard : ∀ᶠ i in U.f, g.Coherent i ∧ g.SafeRank i) :
    (s.wharf x U F g).Basic where
  stock := dx.wellStocked
  guard := guard
  bank := h.regionTest
  roles := h.rolesTest
  exterior_bank :=
    (h.regionSeed.and h.region_disjoint).mono fun _ t => t.1.mono t.2.le_compl_right
  exterior_roles := h.rolesSeed.superset (h.roles_disjoint.mono fun _ t => t.le_compl_right)

theorem Valid.decree_basic (h : s.Valid U) (dx : x.decks d F)
    (guard : ∀ᶠ i in U.f, g.Coherent i ∧ g.SafeRank i) (o) :
    (s.decree x U F g o).Basic :=
  ⟨h.wharf_basic dx guard,F.plainHead_valid⟩

end Theme.Scenery

end OAI.NumberTheory.Langlands.LatticeModifications
