module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.RackBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Drift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import Mathlib.Algebra.BigOperators.Fin

/-!
# A neutral assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

namespace Rail

/-- A neutral tape with a low-cost staircase. -/
structure Ready (U : UFrame I) (R : Rail A n) (w : ℝ) : Prop where
  neutral : ∀ᶠ i in U.f, (R.X i).Neutral
  width : ∀ᶠ i in U.f, (R.X i).rank = w
  cost (ε : ℝ) : 0 < ε → ∀ᶠ i in U.f, ∃ z : Fin (n i + 1) → ℝ,
    (∑ j, z j) ≤ ε ∧ (∀ j, 0 ≤ z j) ∧
      (∀ j, ↑(-(z j) : ℝ) ≤ (R.X i).d ((R.s i).c j))

namespace Ready

variable {R : Rail A n} {w : ℝ} (h : R.Ready U w)

include h

theorem stack : ∀ᶠ i in U.f, (R.s i).Good := by
  filter_upwards [h.cost 1 one_pos] with i hi
  obtain ⟨z, -, -, hz⟩ := hi
  exact fun j => Bundle.d_ne_bot.mp (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hz j))

theorem width_Y : ∀ᶠ i in U.f, (R.Y i).rank = w := by
  filter_upwards [h.stack, h.width] with i hi hw
  exact hi.rank.trans hw

theorem deg_Y : ∀ᶠ i in U.f, (R.Y i).deg = 0 := by
  filter_upwards [h.stack, h.neutral] with i hi hn
  exact hi.deg.trans hn.deg

variable [∀ i, (A i).R.Coherent]

theorem plus (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in U.f, (R.Y i).dPlus 0 ≤ ε := by
  filter_upwards [h.stack, h.neutral, h.cost ε hε] with i hi hn hz
  obtain ⟨z, hz, hpos, hu⟩ := hz
  rw [Fin.sum_univ_castSucc] at hz
  exact ((hi.plus hn (fun j => z j.castSucc) (fun j => hu _)).trans
    (le_add_of_nonneg_right (hpos _))).trans hz

theorem active : R.Active U where
  rank := ⟨w, h.width_Y.mono fun _ e => e.le⟩
  upper ε hε := by
    refine ⟨0, ?_⟩
    filter_upwards [h.plus ε hε] with i hi
    rwa [Bundle.tiltSup_nil, EReal.coe_le_coe_iff]
  lower ε hε := by
    refine ⟨0, ?_⟩
    filter_upwards [h.plus ε hε, h.deg_Y] with i hi hd
    rwa [neg_zero, hd, zero_mul, zero_add, zero_add, Bundle.tiltSup_nil, EReal.coe_le_coe_iff]

end Ready
end Rail

theorem below_real {x : EReal} {a : ℝ} (h : ∀ b : ℝ, a < b → x ≤ ↑b) : x ≤ ↑a := by
  by_contra! hx
  obtain ⟨b, hb, he⟩ := EReal.exists_between_coe_real hx
  exact he.not_ge (h b (EReal.coe_lt_coe_iff.mp hb))

namespace Rack

variable [∀ i, (A i).R.Coherent] {R : Rail A n} {w : ℝ} (m : Rack r R) (h : R.Ready U w)

include h

theorem width : m.Z.rank = w :=
  tendsto_nhds_unique (m.q h.active).tendsto_rank
    (tendsto_const_nhds.congr' (h.width_Y.mono fun _ e => e.symm))

theorem neutral : m.Z.Neutral := by
  have := r.p.coherent
  constructor
  · exact tendsto_nhds_unique (m.q h.active).tendsto_deg
      (tendsto_const_nhds.congr' (h.deg_Y.mono fun _ e => e.symm))
  · intro x
    rw [← EReal.coe_zero]
    refine below_real fun ε hε => (fee_dPlus x).trans ?_
    rw [← Bundle.tiltSup_nil]
    apply le_of_tendsto ((m.q h.active).tendsto_tiltSup_nil tendsto_const_nhds)
    filter_upwards [h.plus ε hε] with i hi
    rwa [Bundle.tiltSup_nil, EReal.coe_le_coe_iff]

end Rack

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
