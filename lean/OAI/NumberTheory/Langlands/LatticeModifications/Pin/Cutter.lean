module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rows
public import OAI.NumberTheory.Langlands.LatticeModifications.Micro.Giant
import OAI.NumberTheory.Langlands.LatticeModifications.BigMicro.Trunc

/-!
# Worker mass bounds
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Real Filter
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

/-- The parameters needed for axial allocation, eventually. -/
structure Cutter (h : Chassis c) (x : Chip) (m : Micro) : Prop where
  enough : Fintype.card c.Osc ≤ m.trunc
  card (w : m.Worker) : (Fintype.card (h.Row m (some w)) : ℝ) ≤ m.lg ^ 100
  wt (w : m.Worker) (r) :
    m.M⁻¹ ≤ h.wt x m (some w) r ∧ h.wt x m (some w) r ≤ m.lg ^ 100

namespace Cutter
variable (c) (x : Chip) (m : Micro)

lemma inv_le_frac (w : m.Worker) :
    (2 ^ (w.1.val + 2) : ℝ)⁻¹ ≤ m.frac w := by
  have ht := m.trunc_pos
  unfold Micro.frac
  apply le_div_self (by positivity)
  · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) ht.ne'))
  · exact sub_le_self _ (by positivity)

private lemma frac_bounds (w : m.Worker) :
    (2 ^ (m.trunc + 2) : ℝ)⁻¹ ≤ m.frac w ∧ m.frac w ≤ 2 := by
  constructor
  · apply le_trans _ (inv_le_frac m w)
    gcongr
    · norm_num
    · exact w.1.isLt.le
  · have u : ((2:ℝ) ^ m.trunc)⁻¹ ≤ 2⁻¹ := by
      gcongr
      exact le_self_pow₀ (by norm_num) m.trunc_pos.ne'
    have t : ((2:ℝ) ^ (w.1.val+2))⁻¹ ≤ 1 := by
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    unfold Micro.frac
    rw [div_le_iff₀ (by linarith)]
    linarith

private lemma normalizer :
    1 ≤ m.probZ ∧ m.probZ ≤ m.recuts.card := by
  unfold Micro.probZ
  constructor
  · simpa using Finset.single_le_sum (f := fun j => exp (-j/2))
      (fun _ _ => (exp_pos _).le) m.zero_mem_recuts
  · simpa using Finset.sum_le_card_nsmul _ _ 1 (fun j hj =>
      exp_le_one_iff.mpr (show -j/2 ≤ 0 by linarith [(m.recut_bounds hj).1]))

private lemma slow :
    ∀ᶠ m in Micro.growing,
      (m.recuts.card : ℝ) ≤ m.lg ∧ (2:ℝ) ^ (m.trunc+2) ≤ m.lg ∧
      exp m.trunc ≤ m.lg := by
  refine Micro.via_big fun U h => ?_
  have card := Eventually.of_forall (f := U.f) (fun m => m.card_recuts_le)
  refine Eventually.and ?_ (Eventually.and ?_ ?_)
  · growth unfold [Micro.trunc] [card,h.scale]
  · growth unfold [Micro.trunc] [h.scale]
  · growth unfold [Micro.trunc] [h.scale]

end Cutter
open Cutter in
theorem cutter (h : Chassis c) (x : Chip) :
    ∀ᶠ m in Micro.growing, Cutter h x m := by
  have enough : ∀ᶠ m in Micro.growing, Fintype.card c.Osc ≤ m.trunc :=
    Micro.via_big fun _ hm => hm.trunc.eventually (eventually_ge_atTop _)
  have cv : (0:ℝ) < Fintype.card c.Variant := by exact_mod_cast Fintype.card_pos
  filter_upwards [Micro.giant, enough, slow, Micro.wrap x.width_pos,
    Micro.wrap cv, Micro.le_shoe (Fintype.card c.Summand)] with m hm he hs wx wv ws
  refine ⟨he,?_,?_⟩
  · intro w
    change (Fintype.card (c.Variant × c.Summand × ↥(m.recuts)) : ℝ) ≤ _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe]
    growth [hm,hs.1,wv,ws]
  · intro w r
    let j := r.2.2.val
    have hj := m.recut_bounds r.2.2.property
    have pw := c.workerW_pos x m w j
    have v : (m.lg^4)⁻¹ ≤ c.variantWidth x m w ∧ c.variantWidth x m w ≤ m.lg^4 := by
      constructor <;> growth unfold [ClockData.variantWidth] [hm,wx,wv,frac_bounds m w,hs.2.1]
    have w' : (m.lg^20)⁻¹ ≤ c.workerW x m w j ∧ c.workerW x m w j ≤ m.lg^20 := by
      constructor <;> growth unfold [ClockData.workerW,Micro.prob,Micro.workerAmp]
        [hm,v,hj.1,hj.2,hs.1,hs.2.2,normalizer m]
    change m.M⁻¹ ≤ m.wt (c.workerW x m w j) ∧ m.wt (c.workerW x m w j) ≤ _
    constructor <;> growth [hm,w',m.le_wt pw,m.wt_le pw]

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
