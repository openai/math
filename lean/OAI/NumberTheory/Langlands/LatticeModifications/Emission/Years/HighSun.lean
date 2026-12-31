module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.ButtonsSunray
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Ceiling

/-!
# Coupon-backed bare axes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission.Years

open Supply PIT Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable (x : Years K T) (U : UFrame I) (p : x.Buttons) (s : ℕ → ℕ)
variable (m : T.Records)

@[instance_reducible]
def axis (w : Qty) : Forge (x.machine m) where
  n := w.height s
  x := w
  allow i _ _ := p i (m i)

/-- Coupons along all nonzero NN rays respect the motion endorsement,
at any rate of mesh growth. -/
def HighSun (F : Face) :=
  ∀ w : Qty, F.Sunray w →
    (x.axis p s m w).Bright w.path (x.edict m U F)

variable {x U p m}

theorem Stocks.axis_stock (h : x.Stocks U p) (sm : ∀ᶠ i in U.f, (m i).Sound)
    (F : Face) (w : Qty) (E k) :
    (x.axis p s m w).Stock (m.station U F) (.any _) E k := by
  apply (h.and sm).mono
  intro i hh _ A a
  obtain ⟨v,g⟩ := hh.1.stock _ hh.2 _ a.legal (a.steps rfl)
  exact ⟨_,hh.1.rank _ hh.2 _ a.legal v g,trivial,g⟩

theorem Stocks.axis_stocks (h : x.Stocks U p) (sm : ∀ᶠ i in U.f, (m i).Sound)
    {d : Deck U} {F} (dm : m.decks d F) (w : Qty) :
    (x.axis p s m w).Stocks (m.station U F) (.any _) :=
  fun _ _ => ⟨_,dm.growing,fun _ _ _ => axis_stock s h sm ..⟩

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
