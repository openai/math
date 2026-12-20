/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Recur
public import OAI.NumberTheory.RankCircuits.Assembly.Luster

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

open Filter
open scoped Whisk

namespace Oath
variable (o : Oath F) {p : Nat.Primes}

omit [PlaceAPI] in
lemma threshold {q x y : ℝˢ} (hx : x ≼ 1) (hy : 0 ≤ y)
    (k : ∀ c, c ≼ₐ[q] 1 → c ≤ₐ[2] y ∨ x ≤ₐ[2] c) :
    x ≤ₐ[2] y := by
  by_contra l
  rcases k ((x+y)/2) (by trop) with h|h <;> trop

lemma pointer_nn (F : Cab z) (u : Aperture) (a) (x) : 0 ≤ (pointer F u a x).val :=
  sq_nonneg _


variable [SQ.Passage] [SQ.PassagePlus]
include o

lemma macro_read (hp : p ∉ z.E.bad) (i : ℤ) :
    ∀ᶠ ξ in Slow, Reads F p i ξ 2 := by
  obtain ⟨ω,m,j,k⟩ := (swell_pos.and (swell_inf.and o.lit.pearl)).exists
  have ask : ∀ᶠ ξ in Slow, Ask F p i ω ξ⁻¹ := o.ask hp i m j
  filter_upwards [ask,slow_tiny,slow_tiny' (show ω⁻¹ ≺ 1 by trop only [m,j])] with ξ v tiny top
  intro α β w h x a r e
  have L := e.2.1
  have H := e.2.2.2.1
  have l := e.2.2.2.2.1
  refine threshold (q := ξ⁻¹) (by unfold lower; trop only [l]) (pointer_nn ..) ?_
  intro c hc
  rcases v α β w h x a c (e.stretch tiny) hc with g | ⟨j,same,u,d,t,g⟩
  · left; dsimp only at g; unfold r; trop only [g]
  right
  let s := play r j
  change s.ell = r.ell at same
  have a' : Pearl ω s := ⟨by trop only [L,same,top,tiny],by trop only [L,same,tiny],u,d,t⟩
  have b : Thick z ((r.pane w h).depth z.main) := by
    rw [e.2.2.2.2.2.2.ok.depth]
    change Thick z (z.main.G.res h)
    rtrop only [H]
  have lo : lower x ≤ₐ[2] (probe F (r.pane w h) s x).val :=
    k p hp s a' _ b x l
  apply lo.trans
  change (probe F (r.pane w h) s x).val ≤ₐ[ξ⁻¹] c at g
  trop only [g]


def Spark (F : Cab z) (ξ ε : ℝˢ) : Prop :=
  ∀ p : Nat.Primes, p ∉ z.E.bad → ∀ i, Reads F p i ξ ε⁻¹

lemma spark : ∀ᶠ ξ in Slow, ∀ᶠ ε in Slow, Spark F ξ ε := by
  have k : ∀ᶠ ξ in Slow, ∀ p : Nat.Primes, p ∉ z.E.bad → ∀ i, Reads F p i ξ 2 := by
    refine eventually_countable_forall.mpr fun p =>
      eventually_countable_forall.mpr fun h => eventually_countable_forall.mpr (o.macro_read h)
  filter_upwards [k] with ξ h
  exact eventually_countable_forall.mpr fun p =>
    eventually_countable_forall.mpr fun hp => eventually_countable_forall.mpr fun i =>
      reads_whisk (h p hp i)
