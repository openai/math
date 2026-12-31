module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Choice
public import OAI.NumberTheory.Langlands.Mor.SatMono
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpCuts

/-!
# Transfer strike by bundle maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

abbrev Floor {R : Arith} (A : R.Bundle) (k c : ℝ) :=
  LowStrike A ⊥ ⊤ k c

namespace LowStrike

variable {R : Arith} {A B : R.Bundle} {q : A.Cut} {v : B.Cut} {k c : ℝ}
variable {f : Mor A.obj B.obj}

local notation:max "g" => A.map B f

theorem weaken {p k'} (h : LowStrike A p q k c) (le : k' ≤ k) :
    LowStrike A p q k' c := fun V lo hi r =>
  (sub_le_sub_right (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr (rk_mono hi))) _).trans
    (h V lo hi r)

theorem push (h : LowStrike A ⊥ q k c) (r : A.Rational q) (B : R.Bundle) (f : Mor A.obj B.obj) :
    LowStrike B ⊥ ((A.map B f).push q) k c := by
  intro V _ hi rv
  have e := (A.map B f).gap_gc q V
  rw [gap, inf_eq_right.mpr hi, gap] at e
  rw [e]
  apply (h _ bot_le inf_le_left (r.inf (rv.pull _ f))).trans
  have d := r.rd_exchange rv f
  rw [sup_eq_left.mpr hi] at d
  linarith only [d]

theorem range_iff (mono : f.SatMono) :
    LowStrike B ⊥ (g).range k c ↔ Floor A k c := by
  rw [← Mor.push_top]
  refine ⟨fun h V _ _ rv => ?_, fun h => h.push A.rational_top B f⟩
  have hi := (g).push_mono (le_top (a := V))
  have e := (g).gap_gc ⊤ ((g).push V)
  rw [((A.monic_map_iff B f).mpr mono.monic).pull_push,
    gap, inf_eq_right.mpr hi, gap, top_inf_eq] at e
  have r := h _ bot_le hi (rv.push B f)
  unfold Bundle.rd at *
  rwa [e, A.d_push B mono, A.d_push B mono] at r

private theorem rd_pull (epi : f.Epic) (r : B.Rational v) :
    A.rd ((g).pull v) = A.rd (g).ker + B.rd v := by
  rw [← EReal.coe_eq_coe_iff, EReal.coe_add, (r.pull _ f).coe_rd, r.coe_rd,
    (A.isSat_ker B f).rational.coe_rd, A.d_pull B epi]

theorem pull (h : LowStrike B ⊥ v k c) (r : B.Rational v) (epi : f.Epic) :
    LowStrike A (g).ker ((g).pull v) k c := by
  intro V lo hi rv
  have hi' := ((g).gc V v).mpr hi
  have e := (g).gap_gc ((g).pull v) ((g).push V)
  have b : (g).pull ((g).push V) = V := by rw [Mor.pull_push, sup_eq_left.mpr lo]
  rw [(A.epic_map B epi).push_pull, b, gap, inf_eq_right.mpr hi', gap, inf_eq_right.mpr hi] at e
  rw [← e]
  have t := rd_pull epi (rv.push B f)
  rw [b] at t
  rw [t, rd_pull epi r, add_sub_add_left_eq_sub]
  exact h _ bot_le hi' (rv.push B f)

variable (iso : (R.η.map f).IsIso) {p : R.Place} {d : ℝ} (pos : 0 ≤ d)

include iso in
private theorem corank (V : B.Cut) :
    rk (⊤ : B.Cut) - rk V = rk (⊤ : A.Cut) - rk ((g).pull V) := by
  have e := (g).gap_gc ⊤ V
  rwa [Mor.push_top, ((A.map_genIso_iff B f).mpr iso).epic.range,
    gap, top_inf_eq, gap, top_inf_eq] at e

include iso pos

theorem forward (h : Floor A k c) (van : p.VanishesTo f d) :
    Floor B (k + p.weight * d) c := by
  intro V _ _ rv
  have r := rv.pull A f
  have e : p.weight * d * (A.rank - rk ((g).pull V)) ≤
      B.deg - B.rd V - (A.deg - A.rd ((g).pull V)) :=
    van.quot_lower r rv iso rfl pos
  have k := h _ bot_le le_top r
  rw [Bundle.rd_top] at k
  rw [Bundle.rd_top, corank iso]
  rw [← show rk (⊤ : A.Cut) = A.rank from Sb.rk_top _] at e
  linarith only [k, e]

theorem backward (h : Floor B k c) (cap : p.CapturesLoss f d) :
    Floor A (k - p.weight * d) c := by
  intro V _ _ rv
  have r := rv.push B f
  have b := ((A.map_genIso_iff B f).mpr iso).monic.pull_push V
  have e : B.deg - B.rd ((g).push V) - (A.deg - A.rd V) ≤
      p.weight * d * (A.rank - rk V) := cap.quot_upper rv r iso b pos

  have k := h _ bot_le le_top r
  rw [Bundle.rd_top, corank iso, b] at k
  rw [Bundle.rd_top]
  rw [← show rk (⊤ : A.Cut) = A.rank from Sb.rk_top _] at e
  linarith only [k, e]

end LowStrike

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
