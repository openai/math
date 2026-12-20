module

public import OAI.NumberTheory.ShaFiniteness.Flags.Calculus

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ops
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory

variable {X I : Type*} [Flags X] [Fintype I]

/-- Operator laws on a domain of flags. -/
structure CashLaw (w : I → ℝ) (D : Set X) (p : (I → X) → X) : Prop where
  pos : ∀ i, 0 < w i
  sum_one : ∑ i, w i = 1
  sup_mem : ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ⊔ y ∈ D
  shift_mem : ∀ ⦃x⦄, x ∈ D → ∀ r, shift x r ∈ D
  mono : ∀ ⦃x y⦄, (∀ i, x i ∈ D) → (∀ i, y i ∈ D) → x ≤ y → p x ≤ p y
  cash : ∀ ⦃x⦄, (∀ i, x i ∈ D) → ∀ r : I → ℝ,
    p (fun i => shift (x i) (r i)) = shift (p x) (∑ i, w i * r i)
  trace : ∀ ⦃x⦄, (∀ i, x i ∈ D) → len (p x) = ∑ i, w i * len (x i)

namespace CashLaw

variable {w : I → ℝ} {D : Set X} {p : (I → X) → X}
variable {x y : I → X} (q : CashLaw w D p)
include q

lemma gap_le (hx : ∀ i, x i ∈ D) (hy : ∀ i, y i ∈ D) :
    gap (p x) (p y) ≤ ∑ i, w i * gap (x i) (y i) := by
  have hz : ∀ i, (x ⊔ y) i ∈ D := fun i => q.sup_mem (hx i) (hy i)
  rw [gap_eq_sup]
  refine (sub_le_sub (len_mono (sup_le (q.mono hx hz le_sup_left)
    (q.mono hy hz le_sup_right))) le_rfl).trans_eq ?_
  rw [q.trace hz, q.trace hy]
  simp only [gap_eq_sup, mul_sub, Finset.sum_sub_distrib, Pi.sup_apply]

lemma call_le (hx : ∀ i, x i ∈ D) (hy : ∀ i, y i ∈ D) (r : I → ℝ) :
    call (p x) (p y) (∑ i, w i * r i) ≤ ∑ i, w i * call (x i) (y i) (r i) := by
  rw [call, ← q.cash hx]
  exact q.gap_le hy fun i => q.shift_mem (hx i) (r i)

lemma call_le_single (hx : ∀ j, x j ∈ D) (hy : ∀ j, y j ∈ D) (i : I)
    (he : ∀ j, j ≠ i → x j = y j) (s : ℝ) :
    call (p x) (p y) s ≤ call (dil (w i) (x i)) (dil (w i) (y i)) s := by
  classical
  let t := s / w i
  have eq : s = w i * t := (mul_div_cancel₀ s (q.pos i).ne').symm
  rw [eq, call_dil _ _ (q.pos i).le]
  have k := q.call_le hx hy (fun j => if j = i then t else 0)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left rfl] at k
  · exact k
  · intro j _ h
    simp [h, he j h, call]
  · intro j _ h
    simp [h]

lemma dist_le_single (hx : ∀ j, x j ∈ D) (hy : ∀ j, y j ∈ D) (i : I)
    (he : ∀ j, j ≠ i → x j = y j) :
    dist (p x) (p y) ≤ w i * dist (x i) (y i) := by
  rw [← dist_dil (q.pos i).le]
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [← area_bt, ← area_bt, area, area]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) (by norm_num)
  · exact Integrable.add (integrableOn_call ..) (integrableOn_call ..)
  · exact Integrable.add (integrableOn_call ..) (integrableOn_call ..)
  · exact fun _ => add_le_add (q.call_le_single hx hy i he _)
      (q.call_le_single hy hx i (fun j h => (he j h).symm) _)

lemma dist_le (hx : ∀ i, x i ∈ D) (hy : ∀ i, y i ∈ D) :
    dist (p x) (p y) ≤ ∑ i, w i * dist (x i) (y i) := by
  classical
  suffices ∀ S : Finset I, (∀ i, i ∉ S → x i = y i) →
      dist (p x) (p y) ≤ ∑ i ∈ S, w i * dist (x i) (y i) from
    this Finset.univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing x with
  | empty =>
    intro he
    have : x = y := funext fun i => he i (by simp)
    simp [this]
  | @insert i S hi ih =>
    intro he
    let z := Function.update x i (y i)
    have zi : z i = y i := Function.update_self ..
    have zj : ∀ j, j ≠ i → z j = x j := fun _ h => Function.update_of_ne h _ _
    have hz : ∀ j, z j ∈ D := by
      intro j
      rcases eq_or_ne j i with rfl|h
      · rw [zi]; exact hy j
      · rw [zj j h]; exact hx j
    rw [Finset.sum_insert hi]
    refine (dist_triangle _ (p z) _).trans (add_le_add ?_ ?_)
    · simpa only [zi] using q.dist_le_single hx hz i (fun j h => (zj j h).symm)
    · have eq : ∀ j ∉ S, z j = y j := by
        intro j hj
        rcases eq_or_ne j i with rfl|h
        · exact zi
        · rw [zj j h, he j (by simp [h,hj])]
      refine (ih hz eq).trans_eq (Finset.sum_congr rfl fun j hj => ?_)
      rw [zj j (ne_of_mem_of_not_mem hj hi)]

lemma lipschitzOn : LipschitzOnWith 1 p {x | ∀ i, x i ∈ D} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [NNReal.coe_one, ← q.sum_one, Finset.sum_mul]
  exact (q.dist_le hx hy).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (q.pos i).le)

end CashLaw

lemma closure_forall_mem {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    (d : ∀ i, Set (Y i)) :
    closure {y : ∀ i, Y i | ∀ i, y i ∈ d i} = {y | ∀ i, y i ∈ closure (d i)} := by
  simpa [pi] using closure_pi_set univ d

lemma _root_.Dense.forall_mem {Y : Type*} [TopologicalSpace Y]
    {d : Set Y} (hd : Dense d) (ι : Type*) : Dense {y : ι → Y | ∀ i, y i ∈ d} := by
  intro y
  rw [closure_forall_mem]
  exact fun _ => hd _

/-- Extend from tuples in a dense domain. -/
def cashExtend {D : Set X} (hd : Dense D) (p : (I → X) → X) : (I → X) → X :=
  (hd.forall_mem I).extend (fun x => p x)

namespace CashLaw

variable {w : I → ℝ} {D : Set X} {p : (I → X) → X}
variable {x y : I → X} (q : CashLaw w D p)
include q

lemma cashExtend_eq (hd : Dense D) (hx : ∀ i, x i ∈ D) :
    cashExtend hd p x = p x :=
  (hd.forall_mem I).extend_eq q.lipschitzOn.to_restrict.continuous ⟨x,hx⟩

lemma continuous_cashExtend (hd : Dense D) : Continuous (cashExtend hd p) :=
  ((hd.forall_mem I).uniformContinuous_extend
    q.lipschitzOn.to_restrict.uniformContinuous).continuous

lemma extend (hd : Dense D) : CashLaw w univ (cashExtend hd p) := by
  have hp := q.continuous_cashExtend hd
  have h := hd.forall_mem I
  refine ⟨q.pos, q.sum_one, fun _ _ _ _ => trivial, fun _ _ _ => trivial, ?_, ?_, ?_⟩
  · suffices ∀ z : (I → X) × (I → X), cashExtend hd p z.1 ≤ cashExtend hd p (z.1 ⊔ z.2) by
      intro x y _ _ hxy
      simpa only [sup_eq_right.mpr hxy] using this (x,y)
    intro z
    induction z using (h.prod h).induction
    · rename_i z hz
      have k := fun i => q.sup_mem (hz.1 i) (hz.2 i)
      rw [q.cashExtend_eq hd hz.1, q.cashExtend_eq hd (x := z.1 ⊔ z.2) k]
      exact q.mono hz.1 k le_sup_left
    · have c : Continuous (fun z : (I → X) × (I → X) => z.1 ⊔ z.2) :=
        continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sup
          ((continuous_apply i).comp continuous_snd)
      exact isClosed_le (hp.comp continuous_fst) (hp.comp c)
  · intro x hx r
    clear hx
    induction x using h.induction
    · rename_i z hz
      rw [q.cashExtend_eq hd hz, q.cashExtend_eq hd (fun i => q.shift_mem (hz i) _), q.cash hz]
    · exact isClosed_eq
        (hp.comp (continuous_pi fun i => (continuous_apply i).shift continuous_const))
        (hp.shift continuous_const)
  · intro x hx
    clear hx
    induction x using h.induction
    · rename_i z hz
      rw [q.cashExtend_eq hd hz, q.trace hz]
    · exact isClosed_eq hp.len (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_apply i).len)

end CashLaw
end OAI.NumberTheory.ShaFiniteness.Ops
