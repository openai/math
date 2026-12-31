module
import OAI.NumberTheory.Langlands.MorMetric
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.Quote
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Assimilate

/-! Buying samples through passive slots. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
variable  {S : Stage M N C} {X : C} {s : Sheet S X}

namespace Sheet.Valid
variable [Measured N] [Measured C] [TensorMeasured C]
variable (hs : s.Valid) (L : S.Laws)
include hs L

lemma sample {I J : Type} [Fintype J]
    {t : ∀ i, Tape I (s.r.p i)} {v : Tape I X}
    (hc : ∀ i, (t i).Carry v (s.stripe i) (hs.exit i)) (z : J → I)
    {p : s.ι → ℝ}
    (ht : ∀ i, rk ((t i).sample (Col.copies J _) z) = p i * len N (s.r.p i))
    (hv : v.mass ≤ ∑ i, p i * rk (s.sector i)) :
    hs.press (Col.num J) (fun i => (t i).sample (Col.copies J _) z) =
      v.sample (Col.copies J X) z ∧ s.Quote p _ (v.sample (Col.copies J X) z) := by
  have h := hs.quote L _ ht
  refine and_iff_left_of_imp (fun e => e ▸ h) |>.mpr ?_
  refine eq_of_le_of_not_lt (semble_sample (fun i => (s.stripe_scales L i).exact) hc z)
    (fun hlt => ?_)
  exact (rk_strictMono hlt).not_ge (((len C).rk_le_src _).trans (hv.trans_eq h.rank.symm))


lemma graph {g : Mor X X} (f : ∀ i, Mor (s.r.p i) (s.r.p i))
    (hf : ∀ i, hs.exit i ≫ₐ g = (s.stripe i).map (f i) ≫ₐ hs.exit i) :
    s.Quote (fun _ => 1) (.plus .one .one) g.graph := by
  have h := hs.quote L (p:=fun _ => 1) (c:=.plus .one .one)
    (fun i => (f i).graph) (fun i => (f i).rk_graph.trans (one_mul _).symm)
  have e : hs.press (.plus .one .one) (fun i => (f i).graph) = g.graph := by
    refine eq_of_le_of_not_lt (semble_graph hf) (fun hlt => (rk_strictMono hlt).ne ?_)
    exact (Quote.flat_rank hs h).trans ((one_mul _).trans g.rk_graph.symm)
  exact e ▸ h

end Sheet.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
