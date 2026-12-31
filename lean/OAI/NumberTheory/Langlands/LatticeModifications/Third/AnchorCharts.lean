module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.ChartChange
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor

/-!
# Anchoring in a third chart

Here `AnchorCharts` specifies one or more chart changes per slot.
For instance there might be a single
change from the first order of the word to an aligned chart (via
exchanges and rotations). We can give several such changes (at most
countably many). Each slot of an offer will need to anchor in
*some* such destination chart, as represented by the following tiers.

`tier` (as for an ordinary pressure bank) requires labels on a
compact set and strings agreeing through positive depth with
a finite list of centers (in the destination chart); we also impose
denominator bounds and the usual offset condition (`Station.Allows`).
We will check compatibility with literal positive-depth
boxes (at limiting tags) and finite unions of compact marked
plaques.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

variable {a : S.QuakeShape} {y : ℕ → S.QuakeShape} {A : Badges} {I : Type}

abbrev δ (n : ℕ) := ((n:ℝ) + 1)⁻¹

lemma δ_pos (n : ℕ) : 0 < δ n := by unfold δ; positivity

lemma δ_mono : Antitone δ := by
  intro i j le
  apply inv_anti₀ (by positivity)
  exact add_le_add_left (by exact_mod_cast le) _

/-- A choice of chart to use for anchoring on this slot; includes how to get there. -/
structure AnchorChart (l : S.Scope p) (a : S.QuakeShape) where
  side : Bool
  dest : Chart l
  transport : ChartChange ⟨a, side⟩ dest

def AnchorChart.fits (g : AnchorChart l a) (n : ℕ) {t : TagList l} (x : (quake a t).Pair) : Prop :=
  ∃ y, g.transport.via t (x.string g.side) y ∧ y.Bounded n ∧ y.Anchored (δ n) n

lemma AnchorChart.fits_mono {g : AnchorChart l a} {n m : ℕ} {t : TagList l} {x : (quake a t).Pair}
    (le : n ≤ m) : g.fits n x → g.fits m x := by
  rintro ⟨y, hy, h, h'⟩
  exact ⟨y, hy, h.weaken (by exact_mod_cast le), h'.mono (δ_mono le) le⟩

/-- One or more choices of anchor charts, per slot. -/
structure AnchorCharts (l : S.Scope p) (y : ℕ → S.QuakeShape) (A : Badges) where
  chart (z : A.slots) (k : ℕ) : AnchorChart l (y z)

namespace AnchorCharts

variable (P : AnchorCharts l y A)

/-- We need the chart-change law for each choice, at the limiting tags. -/
def Valid (v : Venue l y) : Prop :=
  ∀ z k, (P.chart z k).transport.Law (v.tag z)

def tier (r : Station I l y) (n : ℕ) : Set (Σ i, r.poses A i) :=
  {x | r.Allows A n x.1 x.2 ∧ ∀ z, ∃ k ≤ n, (P.chart z k).fits n (x.2.pair z)}

lemma mono (r : Station I l y) : Monotone (P.tier r) := by
  rintro _ _ le _ ⟨h, h'⟩
  refine ⟨h.mono le, fun z => ?_⟩
  obtain ⟨k, hk, f⟩ := h' z
  exact ⟨k, hk.trans le, AnchorChart.fits_mono le f⟩

end AnchorCharts

end OAI.NumberTheory.Langlands.LatticeModifications.Third
