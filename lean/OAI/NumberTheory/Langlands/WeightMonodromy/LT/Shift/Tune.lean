module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Grid

/-!
# Exponents for the two-scale Taylor shift
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift


set_option autoImplicit false
open Real Filter Topology

/-- Parameters for rank r with coefficient degree d;
σ is the slack in the failed rate bound. -/
structure Tune (r d : ℕ) (α σ : ℝ) where
  β : ℝ
  β_pos : 0 < β
  tiny : β < 1/1000
  spare : 20*β < σ
  η : ℝ
  η_pos : 0 < η
  short : 10*η < β
  k : ℕ
  long : 2 < k*η
  δ : ℝ
  δ_pos : 0 < δ
  small : δ < β
  loss : r * d * ((α+1)*η) + k * (d:ℝ) * δ < β
  nonneg : 0 ≤ α
  degree : 0 < d

variable {r d : ℕ} {α σ : ℝ}

private lemma shrink {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ z, 0 < z ∧ z < x ∧ c * z < y := by
  obtain ⟨z,hz,h⟩ := exists_between (lt_min hx (div_pos hy (show 0 < |c|+1 by positivity)))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  exact ⟨z,hz,h1,(mul_le_mul_of_nonneg_right (show c ≤ |c|+1 by linarith [le_abs_self c]) hz.le).trans_lt
    ((lt_div_iff₀' (by positivity)).mp h2)⟩


lemma tune (r) (hd : 0 < d) (ha : 0 ≤ α) (hs : 0 < σ) : Nonempty (Tune r d α σ) := by
  obtain ⟨β,bp,tiny,spare⟩ := shrink (c := 20) (x := 1/1000) (by norm_num) hs
  obtain ⟨η,ep,hη,e⟩ := shrink (c := r*d*(α+1)) (x := β/10) (by positivity) bp
  obtain ⟨k,hk⟩ := exists_nat_gt (2/η)
  obtain ⟨δ,dp,hδ,lo⟩ := shrink (c := k*(d:ℝ)) bp (sub_pos.mpr e)
  refine ⟨⟨β,bp,tiny,spare,η,ep,by linarith only [hη], k,(div_lt_iff₀ ep).mp hk, δ,dp,hδ,?_,ha,hd⟩⟩
  linarith only [lo]

namespace Tune
variable (P : Tune r d α σ)

/-- High tile exponent. -/
def next : ℝ := P.β + (α+1)*P.η

theorem gap : P.β < P.next :=
  lt_add_of_pos_right _ (mul_pos (add_pos_of_nonneg_of_pos P.nonneg one_pos) P.η_pos)

theorem k_pos : 0 < P.k := by
  have h : (0:ℝ) < P.k := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<2).trans P.long) P.η_pos.le
  exact_mod_cast h

theorem next_lt : P.next < α+12 := by
  have a := P.nonneg
  have e : P.η ≤ 1 := by linarith only [P.short, P.tiny]
  unfold next
  linarith only [P.tiny, mul_le_mul_of_nonneg_left e (show 0 ≤ α+1 by positivity)]


theorem kslots : 1 ≤ P.k * d := Nat.mul_pos P.k_pos P.degree

def weight : ℝ := d * P.β
def hole : ℝ := r * d * P.next + (P.k*d - 1 : ℕ) * (P.β + P.δ)
theorem margin : P.hole < (r + P.k:ℝ)*P.weight := by
  unfold hole next weight
  rw [Nat.cast_sub P.kslots, Nat.cast_mul, Nat.cast_one]
  linarith only [P.loss, P.δ_pos]

end Tune
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
