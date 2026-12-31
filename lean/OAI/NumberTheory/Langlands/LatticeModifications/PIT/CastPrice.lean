module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Casting
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Surge
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Fixed and slow prices

A stair grant pays for trials at any constant displacement width,
and thus also for slow diagonal displacement sequences through
widths approaching a limiting price from above. The sample text
the diagonal trial uses in a year depends just on that year's
requested width, not on its yaw or limiting value.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Topology

variable {I D : Type} {M : Machine I} {s : Station I}

/-- Entry with constant width. -/
@[instance_reducible]
def stillEntry (x : Qty) (d : D) : Entry I D := ⟨x,fun _ => x,d⟩

theorem Sluggish.yearly {U : UFrame I} [U.CI] {P : ℕ → I → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ i in U.f, P n i) :
    Sluggish U (fun k => ∀ᶠ i in U.f, P (k i) i) :=
  (stretch (R := fun _ => P) fun _ => h).mono fun _ _ g => g 0

namespace Stair

variable {r : Roles I} {A : I → Tokens} {a : Stair M}

theorem Ready.cash_still (h : a.Ready s r A)
    {x : Qty} (u : s.F.supports x) (d : D) :
    a.Cash s (stillEntry x d) :=
  ⟨.const u, .const h.lane.1 u⟩

theorem Ready.ci (h : a.Ready s r A) : s.U.CI := ⟨_,h.lane.1⟩

theorem Ready.cash_slow (h : a.Ready s r A)
    {x : Qty} {y : ℕ → Qty}
    (u : s.F.supports x)
    (v : ∀ᶠ n in atTop, s.F.supports (y n))
    (l : ∀ᶠ n in atTop, x ≤ y n)
    (t : Tendsto y atTop (𝓝 x)) (d : D) :
    Sluggish s.U (fun k => a.Cash s (D := D) ⟨x,y ∘ k,d⟩) := by
  have := h.ci
  have g : ∀ᶠ n in atTop, ∀ᶠ i in s.U.f, ∀ c,
      Aligned (a.lane i).n (y n c) :=
    v.mono fun _ b => (h.cash_still b d).2.grid
  apply (Sluggish.yearly g).mono
  intro k tk wk
  exact ⟨⟨u,tk.eventually v,tk.eventually l,t.comp tk⟩,
    .of_tendsto h.lane.1 (tk.eventually v) wk (t.comp tk)⟩

end Stair

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
