module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.PaletteDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette

/-!
Effective panel coefficients multiplying *low* lenses, i.e.
`-signed (span _)`. Helpful for both meromorphic voltage and
width computations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

set_option autoImplicit false

variable {Leg : Type} (c : ClockData Leg)

def vote (t : c.Color) : c.Panel → ℝ := -(c.signed (c.span (c.len t)))

lemma vote_leg (t : c.Color) (i : Leg) :
    c.vote t (.inl i) =
      c.len t (c.onset (.inl i)) + c.len t ⟨.inl i, (c.onsetLeg i).rev⟩ := by
  simp [vote]

lemma vote_aux (t : c.Color) (i : c.Aux) :
    c.vote t (.inr i) =
      c.len t ⟨.inr i, (0 : Fin 2)⟩ - c.len t ⟨.inr i, (1 : Fin 2)⟩ := by
  simp [vote]

lemma continuous_vote : Continuous c.vote :=
  continuous_pi fun
    | .inl i => by
      simp only [vote_leg, len]
      exact (continuous_apply _).rexp.add (continuous_apply _).rexp
    | .inr i => by
      simp only [vote_aux, len]
      exact (continuous_apply _).rexp.sub (continuous_apply _).rexp

variable [Fintype Leg]

lemma len_total (t : c.Color) :
    ∑ v : c.Variant, c.len (c.variantColor t v) = ∑ _v : c.Variant, c.len t := by
  funext j
  rw [Finset.sum_apply, Finset.sum_apply, Fintype.sum_option, Fintype.sum_option]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [variantColor, add_right_inj, add_left_inj, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool, add_comm, len_wiggle_sum, two_mul]

lemma vote_total (t : c.Color) :
    ∑ v : c.Variant, c.vote (c.variantColor t v) = ∑ _v : c.Variant, c.vote t := by
  simp only [vote, Finset.sum_neg_distrib, ← map_sum, len_total]

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
