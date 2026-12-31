module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head

/-!
# Change velocity in the same cab

In varying velocity, we hold fixed the entire cab, crown, terrain, wall
and face data. In particular bare and unary awards depending on this
same data but not directly on velocity will stay fixed. Not the peak track!

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open Filter _root_.Topology PIT

variable {I : Type} {M : Machine I}

abbrev Site.drive (P : Site l y) (w : S.clock.Panel → ℝ) : Site l y := { P with s := { P.s with w } }

abbrev Head.drive (H : Head P) (w) : Head (P.drive w) := { H with }
abbrev Cab.drive (r : Cab M P) (w) : Cab M (P.drive w) := { r with }
abbrev Layout.drive (L : Layout P) (w) : Layout (P.drive w) := { L with }

namespace Head

variable {H : Head P} {c : Census} {m : Threshold}

lemma Good.drive (h : H.Good c) (w) : (H.drive w).Good c := { h with }
lemma Enough.drive (h : H.Enough c m) (w) : (H.drive w).Enough c m :=
  { (h.toGood.drive w) with high := h.high }

end Head

namespace Site

lemma fuel_drive (P : Site l y) :
    Continuous fun w => (P.drive w).fuel :=
  S.clock.continuous_fuel.comp ((continuous_const (y:=P.hub)).prodMk continuous_id)

lemma Clear.drive {g} (h : P.Clear g) : ∀ᶠ w in 𝓝 P.s.w, (P.drive w).Clear g := by
  have s' : ∀ᶠ w in 𝓝 P.s.w, 1 < g * (P.drive w).fuel :=
    (isOpen_lt continuous_const (continuous_const.mul P.fuel_drive)).eventually_mem h.stock
  have r' : ∀ᶠ w in 𝓝 P.s.w, ∀ k, 1 < g * w k * P.gap (S.clock.len P.hub) k :=
    eventually_all.mpr fun k => (isOpen_lt continuous_const (g:=fun w : S.clock.Panel → ℝ =>
      g * w k * P.gap (S.clock.len P.hub) k) (by fun_prop)).eventually_mem (h.room k)
  filter_upwards [s',r'] with w s r
  exact ⟨h.pos,s,r⟩


end Site
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
