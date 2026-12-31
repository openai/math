module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.VaporAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spark
import OAI.NumberTheory.Langlands.Calibration.ProbeOps

/-! # Scaling down powered charges acquired through acceleration -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG Calibration

variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
  [AllLengths H]

theorem Spark.scale {C : TriCat.{0}} {S : ActionA C.ac H} {P : Price C} {χ : C → ℝ}
    (h : Spark S P χ) {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) :
    Spark S P (r • χ) := by
  have bound {w} (b : Bound P w 4) : Bound P (r • w) 4 := by
    intro X
    change |r * _| ≤ _
    rw [abs_mul, abs_of_nonneg lo]
    exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans (b X)
  obtain ⟨v, hv, b, supp, t⟩ := h.probe
  refine ⟨?_, bound h.bound, r • v, hv.smul lo, bound b, ⟨?_, ?_⟩,
    fun X a => congrArg (r * ·) (t X a)⟩
  · intro _ _ _ e
    simp only [Pi.smul_apply, smul_eq_mul, h.charge e, mul_add]
  · intro X hx
    simp [supp.1 hx]
  · intro X hx
    simp [supp.2 hx]

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)]
variable {s : Format} {b : Base (U.ranked (fun _ => H)).cat} {x : Station b s}
variable {K : BUP U C} {d : ∀ i, Device H s (C i).triCat}
local notation "bank" => stepBank U (fun _ => H)

theorem Throttle.Accepted.scaled {a : Throttle x K d} (ok : a.Accepted)
    {χ} (h : a.Fast χ) {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) :
    Powered bank x (r • χ) := by
  obtain ⟨ψ, s, t⟩ := h
  exact ok.powered (fun i => (s i).spark.scale lo hi)
    (fun Y X iso => (t Y X iso).const_mul r)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
variable {b : Base S} {s : Format} {x : Station b s} {q : Bank S}

private theorem ratios {r k : ℝ} (lo : 0 ≤ r) (hi : r ≤ k) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ r = k * w := by
  rcases lo.eq_or_lt with e | e
  · exact ⟨0, le_rfl, zero_le_one, by rw [mul_zero, e]⟩
  · have pos := e.trans_le hi
    exact ⟨_, div_nonneg lo pos.le, (div_le_one pos).mpr hi, (mul_div_cancel₀ r pos.ne').symm⟩

theorem quotes_uneven {p n : b.cat → ℝ} {r u k : ℝ}
    (hp : ∀ {w : ℝ}, 0 ≤ w → w ≤ 1 → Powered q x (w • p))
    (hn : ∀ {w : ℝ}, 0 ≤ w → w ≤ 1 → Powered q x (w • n))
    (lr : 0 ≤ r) (lu : 0 ≤ u) (hr : r ≤ k) (hu : u ≤ k) :
    Quotes q x (r • p - u • n) k := by
  obtain ⟨r', l, h, rfl⟩ := ratios lr hr
  obtain ⟨u', l', h', rfl⟩ := ratios lu hu
  refine ⟨lr.trans hr, _, _, hp l h, hn l' h', fun X => ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sub]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
