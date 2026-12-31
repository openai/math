module

public import OAI.NumberTheory.Langlands.Price.PivotStep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Small-height pivot estimate
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open Filter Topology Set
open Complex (I)

public structure Growth (D : ℕ) (α : ℝ) (B : ℝ → ℝ) : Prop where
  pos : 0 < α
  le_one : α ≤ 1
  bound (A) : 1 ≤ B A
  pivot {C : TriCat.{0}} {P : ℂ → Price C} {F d Y A r} :
    Drop P F D d Y A → 0 < r →
    Pivot P r (d + B A * (r/Y)^α)

private lemma enlarge {Y : ℝ} (p : ℝ → Prop)
    (base : ∀ r : ℝ, Y ≤ 16*r → p r)
    (next : ∀ r : ℝ, 0 < r → r ≤ Y → p r → p (r/16)) :
    ∀ r : ℝ, 0 < r → p r := by
  intro r rp
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (Y/r) (by norm_num : (1:ℝ)<16)
  rw [div_lt_iff₀ rp] at h
  induction n generalizing r with
  | zero => rw [pow_zero] at h; exact base _ (by linarith)
  | succ n ih =>
    rcases le_total Y (16*r) with l|l
    · exact base _ l

    rw [pow_succ,mul_assoc] at h
    have k := next (16*r) (by positivity) l (ih (16*r) (by positivity) h)
    rwa [show 16*r/16 = r by ring] at k

public lemma growth (D : ℕ) : ∃ α B, Growth D α B := by
  obtain ⟨c,cp,_,step⟩ := Pivot.step D
  obtain ⟨α,ap,al,rate⟩ :
      ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ 1-c/2 ≤ (1/16:ℝ)^α := by
    have t : ContinuousAt (fun α : ℝ => (1/16:ℝ)^α) 0 := by fun_prop (disch := norm_num)
    exact (eventually_mem_nhdsWithin (s := Ioi 0) |>.and
      (((eventually_le_nhds zero_lt_one).and (t.tendsto.eventually_const_le
        (by rw [Real.rpow_zero]; linarith))).filter_mono nhdsWithin_le_nhds)).exists
  let K := Expansion.cost D 6
  let B (A : ℝ) := max 1 (max (16*(D:ℝ)) (K*A/(c/2)))
  refine ⟨α,B,ap,al,fun _ => le_max_left ..,?_⟩
  intro C P F d Y A r f rp
  have yp := f.y_pos
  have bp : 0 ≤ B A := (by unfold B; positivity)
  intro z hz
  refine enlarge (Y := Y) (fun r => Pivot P r (d+B A*(r/Y)^α)) ?_ ?_ r rp hz

  · intro r l
    have v : 1/16 ≤ (r/Y)^α := by
      calc
        _ ≤ (1/16:ℝ)^α := Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) al
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) ((le_div_iff₀ yp).mpr (by linarith)) ap.le
    have k : 16*(D:ℝ) ≤ B A := le_max_of_le_right (le_max_left ..)
    intro zz mm
    exact Pivot.mono (f.vertical.pivot r) le_rfl (by
      linarith only [mul_le_mul_of_nonneg_left v bp,k,Nat.cast_nonneg (α := ℝ) d]) mm
  · intro r t l h
    have u : r/Y ≤ (r/Y)^α := Real.self_le_rpow_of_le_one (by positivity)
      ((div_le_one yp).mpr l) al
    have ka : K*A ≤ B A * (c/2) :=
      (div_le_iff₀ (by positivity)).mp (le_max_of_le_right (le_max_right ..))
    have v := mul_le_mul ka u (by positivity) (by positivity)
    intro zz mm
    refine Pivot.mono (step f t l (by simp; positivity) h) le_rfl ?_ mm
    rw [show r/16/Y = r/Y * (1/16) by ring, Real.mul_rpow (by positivity) (by norm_num)]
    change _ + K*A*(r/Y) ≤ _
    linarith only [v,mul_le_mul_of_nonneg_left rate (by positivity : 0 ≤ B A * (r/Y)^α)]



namespace Growth

variable {C : TriCat.{0}} {P : ℂ → Price C} {F : C → Polynomial ℂ} {D d : ℕ}
  {Y A α : ℝ} {B : ℝ → ℝ}

public lemma rise (h : Growth D α B) (f : Drop P F D d Y A)
    {x y t : ℝ} (yp : 0 < y) (yt : y ≤ t) (X : C) :
    (P ⟨x,t⟩).mass X ≤ ((t/y)^d * Real.exp (B A/α * (t/Y)^α)) * (P ⟨x,y⟩).mass X := by
  let g u := B A/α * (u/Y)^α
  let m u := d * Real.log u + g u
  have ap := h.pos
  have Yp := f.y_pos
  have der u (i : u ∈ Icc y t) :
      HasDerivAt m ((d + B A * (u/Y)^α)/u) u := by
    have up := yp.trans_le i.1
    have q := div_pos up Yp
    have du := ((Real.hasDerivAt_log up.ne').const_mul (d:ℝ)).add
      ((((hasDerivAt_id' u).div_const Y).rpow_const (p := α) (Or.inl q.ne')).const_mul (B A/α))
    rw [Real.rpow_sub_one q.ne'] at du
    convert! du using 1
    field_simp

  have vel u (i : u ∈ Icc y t) v (hv : v ∈ velocities P ⟨x,u⟩) :
      (I*v).re ≤ (d + B A * (u/Y)^α)/u := by
    have up := yp.trans_le i.1
    have s := h.pivot f up (z := ⟨x,u⟩) up (u*I) (by simp) (by simp [abs_of_pos up]) v hv
    rw [mul_pow,Complex.I_sq] at s
    rw [le_div_iff₀ up]
    simp [sq] at s ⊢
    apply le_of_mul_le_mul_left _ up
    linarith only [s]
  refine ((f.vertical.upward yp yt).mass_upper der vel X).trans
    (mul_le_mul_of_nonneg_right ?_ ((P _).mass_nonneg X))
  have e : Real.exp (d * (Real.log t - Real.log y)) = (t/y)^d := by
    rw [Real.exp_nat_mul,Real.exp_sub, Real.exp_log yp,Real.exp_log (yp.trans_le yt)]
  rw [← e, ← Real.exp_add, Real.exp_le_exp]
  have b : 0 ≤ B A := zero_le_one.trans (h.bound A)
  unfold m g
  linarith only [show 0 ≤ B A/α * (y/Y)^α by positivity]

end Growth
end OAI.NumberTheory.Langlands.Price
