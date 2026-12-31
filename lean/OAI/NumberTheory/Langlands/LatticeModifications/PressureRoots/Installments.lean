module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Increase = integral

Check the mixed formula for energy increase indeed computes the
real integral of the component pairing along the segment.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Wall AG MeasureTheory Filter
open scoped Topology

variable {R : Roster} {S : Shape R} {A : Ordnance S} {X : A.Rig}

-- Same argument as ../Wall/Ordnance/Reserve.
public lemma continuous_mixture {C : X.farm.Crop} (hc : C.Honest)
    (a b : EPicR X.farm.special.gd) (i n) (xs) :
    Continuous fun t : ℝ => C.mass (xs ++ List.replicate n (a + t • b)) i := by
  induction n generalizing xs with
  | zero => simp [continuous_const]
  | succ n ih =>
    refine ((ih (a :: xs)).add (continuous_id'.mul (ih (b :: xs)))).congr fun t => ?_
    rw [List.replicate_succ,hc.cup_perm List.perm_middle i]
    simp only [List.cons_append,hc.cup_add,hc.cup_smul,Pi.add_apply,Pi.mul_apply]


public lemma continuous_load {C : X.farm.Crop} (hc : C.Honest)
    (a b : EPicR X.farm.special.gd) (i) :
    Continuous fun t : ℝ => C.load (a + t • b) i :=
  continuous_mixture hc a b i C.dim []

namespace Column

variable (c : Column X)
local notation "Ht" => VDivR X.farm.param

private lemma polar_add (x d : Ht) (t : ℝ) :
    c.polar (x + t • d) = c.polar x + t • (-X.farm.cl d) := by
  rw [polar,polar,map_add,map_smul,smul_neg]; abel

public lemma continuous_flow (ok : c.C.Honest) (x d : Ht) :
    Continuous fun t : ℝ => ∑ i, c.level d i * c.mass (x + t • d) i := by
  simp only [mass,polar_add]
  exact continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_const.mul (continuous_load ok ..))

/-- Energy rate from x to y with displacement divided out,
d denoting the rate of displacement along this line. -/
private noncomputable def rate (x y d : Ht) : ℝ :=
  c.σ * ((∑ k ∈ Finset.range (c.C.dim + 1), ∑ i,
    c.level d i * c.C.mass
      (List.replicate (c.C.dim - k) (c.polar x) ++ List.replicate k (c.polar y)) i) /
    (c.C.dim + 1 : ℝ))

private lemma continuous_rate (ok : c.C.Honest) (x d : Ht) :
    Continuous fun t : ℝ => c.rate x (x + t • d) d := by
  simp only [rate,polar_add]
  exact continuous_const.mul ((continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (continuous_mixture ok ..)).div_const _)

private lemma increase_slope (x d : Ht) (t : ℝ) :
    c.increase x (x + t • d) = t * c.rate x (x + t • d) d := by
  change c.rate x _ (_ - _) = _
  rw [add_sub_cancel_left,rate,rate,mul_left_comm t,← mul_div_assoc t]
  have sm i : c.level (t • d) i = t * c.level d i := by
    rw [level,map_smul,smul_eq_mul,level]; ring
  simp only [sm,mul_assoc,← Finset.mul_sum]

private lemma rate_diag (x d : Ht) :
    c.rate x x d = ∑ i, c.level d i * c.mass x i := by
  let a := ∑ i, c.level d i * c.C.load (c.polar x) i
  calc
    _ = c.σ * ((∑ _k ∈ Finset.range (c.C.dim + 1), a) / (c.C.dim + 1 : ℝ)) := by
      refine congrArg (fun b => c.σ * (b / (c.C.dim + 1 : ℝ)))
        (Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i _ => ?_)
      rw [← List.replicate_add,
        Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rfl
    _ = c.σ * a := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ (by positivity)]
    _ = _ := by
      unfold a
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..


public lemma derivative (ok : c.C.Honest) (x d : Ht) (t : ℝ) :
    HasDerivAt (fun u : ℝ => c.increase x (x + u • d))
      (∑ i, c.level d i * c.mass (x + t • d) i) t := by
  let y := x + t • d
  have lim := (c.continuous_rate ok y d).continuousWithinAt
    (x := 0) (s := ({0}ᶜ : Set ℝ))
  change Tendsto _ _ (𝓝 (c.rate y (y + (0:ℝ) • d) d)) at lim
  rw [zero_smul,add_zero,c.rate_diag] at lim
  refine hasDerivAt_iff_tendsto_slope_zero.mpr (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with e he
  change _ = e⁻¹ * (c.increase x _ - c.increase x y)
  rw [add_smul, ← add_assoc, ← c.increase_add ok x y, add_sub_cancel_left,
    increase_slope, inv_mul_cancel_left₀ (show e ≠ 0 from he)]

public theorem integral (ok : c.C.Honest) (g h : Ht) :
    (∫ t : ℝ in 0..1, ∑ i, c.level (h-g) i * c.mass (g + t • (h-g)) i) =
      c.increase g h := by
  have self : c.increase g g = 0 := by
    rw [increase, ok.delta_self, mul_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => c.derivative ok g (h-g) _)
    ((c.continuous_flow ok g (h-g)).intervalIntegrable ..)]
  simp [self]
end Column
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
