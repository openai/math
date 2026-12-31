module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Mosaic
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridAPI

/-!
# Firing one caliper

Package a successful plate grid in an album venue. This is used
both in large-width estimates and for sensing, always pricing
at the same point as is used for charge budgets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

variable {d : ℕ}

namespace Plate

variable (p : Plate d 0)

/-- Half-step aperture. -/
def notch (x : p.Point) : ℚ := (1 + p.grade x)/2

lemma half_le (x : p.Point) : 1/2 ≤ p.notch x := by
  unfold notch
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (p.grade_nonneg x)) (by norm_num)

/-- Box terms. -/
abbrev Pin : Type := Panel.Index (p := p.panel) p.budget .box

def pin (i : p.Pin) : p.Point := Panel.entry p.budget .box i

end Plate

open scoped Ac

universe u

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

structure Caliper (p : Plate d 0) (x : Hall S) extends Mosaic x p.panel where
  price : Price x.cat

namespace Caliper

variable {p : Plate d 0} {x y : Hall.{u} S}

abbrev stand (a : Caliper p x) := a.toMosaic.booth p.budget a.price

def Quotes (a : Caliper p x) (bank : Bank S) (χ : x.cat → ℂ) (K : ℝ) : Prop :=
  a.stand.Good ∧ ∃ k : ℝ, k ≤ K ∧ Deal.CQuotes bank a.stand χ k

variable {a : Caliper p x} {bank : Bank S} {χ : x.cat → ℂ} {K : ℝ}

lemma Quotes.lit (h : a.Quotes bank χ K) : Deal.Lit bank x χ :=
  let ⟨k,_,q⟩ := h.2
  ⟨_,h.1,k,q⟩

lemma Quotes.mono (h : a.Quotes bank χ K) {L} (hl : K ≤ L) :
    a.Quotes bank χ L :=
  let ⟨k,b,q⟩ := h.2
  ⟨h.1,k,b.trans hl,q⟩

variable [TensorMeasured S] [ValueAPI.{max u 1,max u 1}]
  [PlotAPI.{max u 1,max u 1,max u 1}]
  {ψ : y.cat → ℂ} {b : Caliper p y} {L : ℝ}
  {M : Type} [GeneralizedBooleanAlgebra M] {D : Deal x y M}

lemma bound (h : D.Plays bank) (q : a.Quotes bank χ K) (r : b.Quotes bank ψ L) (Ω : M) :
    ‖D.color bank Ω χ ψ‖ ≤ 16 * K * L *
      ∑ᶠ i, ∑ᶠ j, D.mass (a.tile (p.pin i)) (b.tile (p.pin j)) Ω := by
  obtain ⟨ha,k,hk,q⟩ := q
  obtain ⟨hb,l,hl,r⟩ := r
  refine (h.accounts.bound ha hb q r Ω).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have : 0 ≤ K := q.1.1.trans hk
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hl r.1.1 (by positivity)
  · obtain ⟨_,hu⟩ := h.batch.lifts b.stand.box Ω
    rw [← (hu.assembly _).attains]
    exact (len _).nonneg _

end Caliper
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
