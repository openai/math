module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.AsymptoticBounds
import OAI.NumberTheory.Vojta.Unbounded.Switch.ValuationsAtVaryingPlaces

/-!
# Varying-place compactness

A spot over a Stage is an ultrafilter of places and associated coarse
valuation on the working field. A valuation comparison means the same
comparison (on representatives) at that ultrafilter of places, up to some
constant factor depending only on the underlying rational place and equal
to one except at finitely many of these. In particular at an escaping spot
(base places go to infinity) it means the exact comparison.

Thus one can transfer a local comparison proved with valuation theory back
to comparisons within the number fields themselves. `Spot.compact` allows
passing from finite data for each spot to joint finite data at all places;
e.g. to obtain a single finite list of charts and a single set of adèlic
error bounds.
-/

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

@[expose] public section

/-- A finitely supported error term, on the places of the rationals. -/
abbrev Error := Option Nat.Primes →₀ ℝ

abbrev Site (s : Stage) := Σ i, Place (s.F i)

structure Spot (s : Stage) where
  l : Ultrafilter s.Site
  proj : Tendsto Sigma.fst l.toFilter s.u.toFilter
  O : ValuationSubring s.K
  rat : ∀ q, algebraMap ℚ s.K q ∈ O
  test {x y : s.K} {a b : ∀ i, s.F i} :
    Ultrafield.mk a = s.inc x → Ultrafield.mk b = s.inc y →
      (O.valuation x ≤ O.valuation y ↔ ∃ C : Error,
        ∀ᶠ z in l.toFilter, z.2.abv (a z.1) ≤ Real.exp (C z.2.base) * z.2.abv (b z.1))

end

namespace Spot

variable {s : Stage}

@[expose] public def Escapes (p : Spot s) : Prop :=
  ∀ v, ∀ᶠ z in p.l.toFilter, z.2.base ≠ v

public lemma test_exact (p : Spot s) (he : p.Escapes) {x y : s.K} {a b : ∀ i, s.F i}
    (ha : Ultrafield.mk a = s.inc x) (hb : Ultrafield.mk b = s.inc y) :
    p.O.valuation x ≤ p.O.valuation y ↔
      ∀ᶠ z in p.l.toFilter, z.2.abv (a z.1) ≤ z.2.abv (b z.1) := by
  refine (p.test ha hb).trans ⟨?_, fun h => ⟨0, by simpa⟩⟩
  rintro ⟨C, hC⟩
  filter_upwards [hC, RationalCharts.eventually_bound_zero p.l he C] with z hz hz'
  rwa [hz', Real.exp_zero, one_mul] at hz

public lemma escapes_of_outside (p : Spot s) {I : Type}
    {x : I → s.K} {S : ∀ i, Finset (Place (s.F i))} (hS : Admissible x S)
    (h : ∀ᶠ z in p.l.toFilter, z.2 ∉ S z.1) : p.Escapes := by
  intro v
  filter_upwards [h, p.proj.eventually (hS.exhaust v)] with z hz he h'
  exact hz (he _ h')

private lemma compact_aux {A B : Type*} {g : Filter A} {f : B → A → Prop}
    [Nonempty B] (hd : Directed (· ≤ ·) f)
    (h : ∀ u : Ultrafilter A, u.toFilter ≤ g → ∃ b, ∀ᶠ z in u.toFilter, f b z) :
    ∃ b, ∀ᶠ z in g, f b z := by
  by_contra bad
  let k b := g ⊓ 𝓟 {z | ¬ f b z}
  have anti {a b} (hab : f a ≤ f b) : k b ≤ k a :=
    inf_le_inf_left _ (principal_mono.mpr (fun z => mt (hab z)))
  have ex : (⨅ b, k b).NeBot := iInf_neBot_of_directed'
    (fun a b => (hd a b).imp fun _ h' => ⟨anti h'.1, anti h'.2⟩)
    (fun b => frequently_iff_neBot.mp (not_eventually.mp (fun hb => bad ⟨_, hb⟩)))
  obtain ⟨u, hu⟩ := exists_ultrafilter_iff.mpr ex
  obtain ⟨b, hb⟩ := h u
    ((hu.trans (iInf_le k (Classical.ofNonempty))).trans inf_le_left)
  have : ∀ᶠ z in u.toFilter, ¬ f b z :=
    le_principal_iff.mp ((hu.trans (iInf_le k b)).trans inf_le_right)
  exact (hb.and this).exists.choose_spec.elim (fun h1 h2 => h2 h1)

/-- For an assertion `f b` on sites depending on auxiliary data `b`:
if it gets weaker on enlarging the data, and for each spot one has some
choice for which the assertion holds at the spot, then there are data
such that, for late stages, the assertion holds at every place. -/
public lemma compact {B : Type*} [Nonempty B] {f : B → s.Site → Prop}
    (hd : Directed (· ≤ ·) f)
    (h : ∀ p : Spot s, ∃ b, ∀ᶠ z in p.l.toFilter, f b z) :
    ∃ b, ∀ᶠ i in s.u.toFilter, ∀ v, f b ⟨i, v⟩ := by
  have he : ∃ b, ∀ᶠ z in comap Sigma.fst s.u.toFilter, f b z := by
    apply compact_aux hd
    intro u hu
    have hp := map_le_iff_le_comap.mpr hu
    obtain ⟨O, hr, ht⟩ := RationalCharts.exists_spot s.inc u hp
    exact h ⟨u, hp, O, hr, ht⟩
  exact he.imp fun _ hb => (eventually_comap.mp hb).mono fun _ hv _ => hv _ rfl

end Spot
end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
