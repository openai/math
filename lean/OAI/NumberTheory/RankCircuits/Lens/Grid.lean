/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore
public import OAI.NumberTheory.RankCircuits.Lens.Sized

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

namespace RateGrid
variable (G : Scale)

def count : ℕˢ := hnceil G.v

@[internal] def size : ℝˢ := count G

@[trop_trigger size] theorem size_bounds : G.v ≤ size G ∧ size G < G.v + 1 := by
  have p : 0 ≤ G.v := by trop
  unfold size count
  standardize with p
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one p⟩

@[trop_unfold] abbrev N : G.R := G.res (size G)
theorem N_pos : 0 < N G := by rtrop

theorem tiny_inverse {g : Scale} (e : g < G) : g.Tiny ((N G)⁻¹).val := by rtrop

@[internal] def Index := HFin (count G)

theorem card : (hcard (Index G) : ℝˢ) = size G := by simp [Index,size]

instance : HFinite (Index G) := by unfold Index; infer_instance
instance : G.Small (Index G) := ⟨inferInstance, by rw [card]; trop⟩
instance : Nonempty (Index G) := by
  have p : 0 < size G := by trop
  standardize with p
  exact ⟨⟨0,by exact_mod_cast p⟩⟩

variable {G}

@[internal] def l (i : Index G) : ℝˢ := hval i / size G
@[internal] def r (i : Index G) : ℝˢ := ((hval i + 1 : ℕˢ) : ℝˢ) / size G

theorem bounds (i : Index G) :
    0 ≤ l i ∧ l i < r i ∧ r i ≤ 1 ∧ (r i - l i)*size G = 1 := by
  have p : 0 < size G := by trop
  standardize with p
  refine ⟨?_,?_,?_,?_⟩ <;> cash [i.isLt]

theorem step (i : Index G) :
    (G.res (r i) - G.res (l i))*N G = 1 := by
  obtain ⟨_,_,_,e⟩ := bounds i
  rw [← Scale.res_sub (by trop) (by trop), ← Scale.res_mul (by trop) (by trop),e]
  simp

abbrev avg (G : Scale) : (Index G → G.R) → G.R := rexpect (HDist.unif (Index G))

theorem avg_eq_sum {f : Index G → G.R} (h : Legal f) :
    avg G f = Scale.sum f / N G := by
  rw [avg, rexpect_unif h, card]

theorem sum_diff {f : ℝˢ → G.R} (h : Legal f) :
    (Scale.sum fun i : Index G => f (r i) - f (l i)) = f 1 - f 0 := by
  have sm : G.Small (HFin (count G)) := inferInstanceAs (G.Small (Index G))
  have p : 0 < size G := by trop
  refine (Legal.sum_step (f := fun i => f ((i : ℝˢ) / size G)) (by legal) (count G)).trans ?_
  rw [show ((count G : ℝˢ) / size G) = 1 from div_self p.ne',
    show ((0 : ℕˢ):ℝˢ) / size G = 0 by standardize; simp]

/-- Telescoping increments on the rate grid. -/
theorem telescope (f : ℝˢ → G.R) (h : Legal f := by legal) :
    f 1 - f 0 = N G * avg G (fun i => f (r i) - f (l i)) := by
  rw [avg_eq_sum (by legal),sum_diff h,mul_div_cancel₀ _ (N_pos G).ne']

open scoped Tally

/-- Left and right sampling. -/
theorem lag (f : ℝˢ → G.R) (h : Legal f := by legal) :
    avg G (fun i => f (l i)) =
    avg G (fun i => f (r i)) + (N G)⁻¹ * (f 0 - f 1) := by
  rw [← neg_sub (f 1), telescope _ h]
  focus_sum
  intro
  cash [N_pos G]

/-- Fraction of the i-th interval before q. -/
def fraction (q : ℝˢ) (i : Index G) : G.R :=
  N G * (G.res (min (r i) (max 0 q)) - G.res (min (l i) (max 0 q)))

@[legal] theorem legal_fraction : Legal (@fraction G) := by
  change Legal (fun q (i : Index G) => N G *
    (G.res' (min (r i) (max 0 q)) (by trop [bounds i]) -
    G.res' (min (l i) (max 0 q)) (by trop [bounds i])))
  legal

variable {q : ℝˢ} {i : Index G}

theorem fraction_one (h : r i ≤ q) : fraction q i = 1 := by
  rw [fraction,min_eq_left (by trop),min_eq_left (by trop [bounds i]),mul_comm,step]

theorem fraction_zero (h : q ≤ l i) : fraction q i = 0 := by
  rw [fraction,min_eq_right (by trop [bounds i]),min_eq_right (by trop [bounds i]),sub_self,mul_zero]

theorem fraction_bounds (q : ℝˢ) (i : Index G) :
    0 ≤ fraction q i ∧ fraction q i ≤ 1 := by
  unfold fraction
  constructor
  · exact mul_nonneg (N_pos G).le (by rtrop [bounds i])
  · rw [← step i,mul_comm]
    exact mul_le_mul_of_nonneg_right (by rtrop [bounds i]) (N_pos G).le

theorem avg_fraction (G : Scale) (p : 0 ≤ q) (h : q ≤ 1) :
    avg G (fraction q) = G.res q := by
  let f (x : ℝˢ) := G.res' (min (max 0 x) q) (by trop)
  have e : G.res q = f 1 - f 0 := by
    simp [f,Scale.res',min_eq_right h,min_eq_left p]
  rw [e,telescope f]
  focus_sum
  intro i
  simp [f,fraction,Scale.res',max_eq_right p,max_eq_right (bounds i).1,
    max_eq_right ((bounds i).1.trans (bounds i).2.1.le)]

end RateGrid
end OAI.NumberTheory.RankCircuits.Square
