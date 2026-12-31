module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Nocturne
import OAI.NumberTheory.Langlands.TerminusInk

/-!
# Making signals

From backed torches, assuming local laws.
Through the ward, unary high is tight; so uniform ordinary quotes
give flavor, and we can post the letters by the XP posting lemma.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type}
variable {σ : Theme I} {τ : Theme J}
variable {U : UFrame I} {V : UFrame J}


open XP

variable {x : Years K σ} {t : Narrow x} {F : Face} {m : σ.Records}
variable {S : Finset ℕ} {k : ℚ} {p : x.Buttons} {s : ℕ → ℕ} {vol : Qty → ℝ}
variable (h : t.Backed U (F.onSlots S) k m p s)
local notation "D" => t.duo (F.onSlots S) k m
local notation "loc" => m.station U (F.onSlots S)
local notation "letter" => light t U F m

variable [OpenWater]

include h

omit [Serre.Available] in
private theorem holds : (D).Holds loc := by
  have f := h.choose_spec
  have w := f.aboard.sail.ward _ _ f.fluent.heading f.fluent.regular.toRates f.lit.stretch
  exact w.holds

omit [Serre.Available] in
private theorem strong {q r : Qty} {b} (pq : opening F S k q b) (pr : opening F S k r b)
    (le : q ≤ r) :
    Tight loc (q.onSlots S) (r.onSlots S) ((letter).plate b) ((letter).plate b) := by
  have e : q.onSlots S ≤ r.onSlots S := by
    intro i
    unfold Qty.onSlots
    dsimp
    split
    · exact le i
    · exact le_rfl
  exact (holds h _ _ pq (r.onSlots S) pr.white e).2 false

private theorem eligible (sa : Salad loc (x.lamp m) vol) :
    (letter).axis.Eligible S (opening F S k) where
  flavor {q b} pq := by
    obtain ⟨r, _, v⟩ := h.choose_spec.lit.pledge.quotes (q.onSlots S)
    have eq := v _ pq
    rw [Duplex.Quote, h.dark] at eq
    have f := sa.flavor (strong h pq pq le_rfl) eq
    exact ⟨_,fun sw => f.length (Solo.sharp sw), fun sw tw => f.sends (Solo.sharp sw) (Solo.sharp tw)⟩
  sends pq pr le _ _ sm sn f :=
    sa.sends sm.sharp sn.sharp (strong h pq pr le sm.sharp sn.sharp f)

variable [HarborCore] [Service] [Bare.Hand] [Illumination]

private theorem posts : Posts S (opening F S k) (fun i => (x i).regionSeed) letter := by
  intro q b pq
  have g := h.posts (page := ⟨fun _ => .zero _ _,q.onSlots S,fun _ => 0,b⟩) pq
  exact ⟨fun v => g.ok (Solo.sharp v), fun v => g.stock (Solo.sharp v),
    fun v w => g.sends (Solo.sharp v) (Solo.sharp w), fun v => g.shadow (Solo.sharp v)⟩

omit h

theorem signalLaw : SignalLaw := by
  intro K _ I σ x t U F m S k p s vol h sa
  exact {
    salad := ⟨_, sa⟩
    wealth := h.choose_spec.aboard.toFoundation.wealth
    eligible := eligible h sa
    posts := posts h
    tight := fun _ _ pq => strong h pq pq le_rfl
    ord := fun q b pq =>
      h.choose_spec.lit.pledge.rates.anti pq pq
        (by change 0 ≤ b - b; exact sub_nonneg.mpr le_rfl) false
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
