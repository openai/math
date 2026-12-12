module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws

/-!
# Convexity under diagonal scaling

Rescale rows at a single site by prescribed real powers of a parameter.
For a convex combination of two parameter values, select one endpoint
on each row and assemble the tensor with local diagonal maps. Tensor
powers remove the fixed cost of summing the two contributions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat UltrametricAbsoluteValue
open Filter Topology
open scoped Classical Matrix

namespace NonarchimedeanPrice
variable {F X J : Type} [Field F] [UltrametricAbsoluteValue F] [Finite X] [Nonempty X]
  {t : ℝ} (P : NonarchimedeanPrice F t) {L : Layout Plane X}
  {c : Plane} {f : X → J}

private lemma piecewise {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hf : L.At c f)
    {x : X → F} (hx : x ≠ 0) (y : Bool → X → F) (r : Bool → ℝ) (g : Bool → J → F) (goal : ℝ)
    (e : ∀ b i, g b (f i) * y b i = x i)
    (ok : ∀ j, ∃ b, ν (g b j) ≤ Real.exp (r b))
    (h : ∀ b, r b * t + P.log L (y b) ≤ goal) :
    P.log L x ≤ width s * Real.log 2 + goal := by
  choose k hk using ok
  let m b j := if b = k j then g b j else 0
  let z b i := m b (f i) * y b i
  have zx : ∑ b, z b = x := by
    ext
    simp only [z,m,Finset.sum_apply,ite_mul,e,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← zx, ← show (Fintype.card Bool : ℝ) = 2 from by simp]
  refine P.log_sum_le hs hL (zx ▸ hx) ?_
  intro b hz
  have hy : y b ≠ 0 := fun h' => hz (by ext; simp [z,h'])
  refine le_trans ?_ (h b)
  rw [← Real.exp_le_exp,P.exp_log L hz,Real.exp_add,P.exp_log L hy]
  rw [show Real.exp (r b * t) = Real.exp (r b) ^ t by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]]
  refine P.mask_bound (hf.then_apply (m b)).pure ?_ _
  intro i
  by_cases h' : b = k (f i)
  · subst b; simpa [m] using hk (f i)
  · simp [m,h',(Real.exp_pos _).le]

private lemma defect {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hf : L.At c f)
    (x : ℝ → X → F) (hx : ∀ r, x r ≠ 0)
    (pitch : J → ℝ) (g : ℝ → ℝ → J → F)
    (e : ∀ u v i, g u v (f i) * x u i = x v i)
    (gn : ∀ u v j, ν (g u v j) = Real.exp ((v-u) * pitch j))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : ℝ) :
    P.log L (x (a*u+b*v)) ≤ width s * Real.log 2 + (a * P.log L (x u) + b * P.log L (x v)) := by
  let slope := (P.log L (x v) - P.log L (x u)) / t
  let node j := cond j u v
  refine P.piecewise hs hL hf (hx _) (fun j => x (node j))
    (fun j => cond j (b*slope) (-(a*slope))) (fun j => g (node j) _) _ (fun _ => e _ _) ?_ ?_
  · intro i
    simp only [gn,Real.exp_le_exp]
    rcases le_total ((v-u) * pitch i) slope with h|h
    · refine ⟨true, ?_⟩
      simp only [node,cond]
      linear_combination b * h + u * (pitch i) * hab
    · refine ⟨false, ?_⟩
      simp only [node,cond]
      linear_combination a * h + v * (pitch i) * hab
  · have eq : slope * t = _ := div_mul_cancel₀ _ P.tpos.ne'
    rintro (_ | _) <;> simp only [node,cond]
    · linear_combination - a * eq - P.log L (x v) * hab
    · linear_combination b * eq - P.log L (x u) * hab

lemma log_diag_convex (hf : L.At c f)
    (x : X → F) (pitch : J → ℝ) (d : ℝ → J → F)
    (hd : ∀ r j, ν (d r j) = Real.exp (r * pitch j)) :
    ConvexOn ℝ Set.univ (fun r => P.log L (fun i => d r (f i) * x i)) := by
  let y r i := d r (f i) * x i
  change ConvexOn ℝ Set.univ (fun r => P.log L (y r))
  by_cases hx : x = 0
  · have he r : y r = 0 := by ext; simp [y,hx]
    simp only [he]
    exact convexOn_const _ convex_univ
  have dn r j : d r j ≠ 0 := ν.pos_iff.mp (by rw [hd]; positivity)
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  simp only [smul_eq_mul]
  by_contra! h
  let s := insert 0 L.finite_supp.toFinset
  obtain ⟨n,hn⟩ := exists_nat_gt (width s * Real.log 2 /
      (P.log L (y (a*u+b*v)) - (a * P.log L (y u) + b * P.log L (y v))))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hn
  have loc : (L.pow n).At c (fun i j => f (i j)) :=
    fun i k r => funext fun j => hf _ _ (r j)
  have yn r : tpow (y r) n ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    intro hz
    have eq := congrFun hz (fun _ => i)
    change x i ≠ 0 at hi
    simp [tpow,y,dn,hi] at eq
  let g u v (k : Fin n → J) := ∏ j, d v (k j) / d u (k j)
  have act r r' i : g r r' (fun j => f (i j)) * tpow (y r) n i = tpow (y r') n i := by
    simp [tpow,y,g,-Finset.prod_div_distrib,← Finset.prod_mul_distrib, ← mul_assoc,dn]
  have cost r r' k : ν (g r r' k) = Real.exp ((r'-r) * ∑ j, pitch (k j)) := by
    simp [g,hd,Finset.mul_sum,Real.exp_sum,sub_mul,Real.exp_sub]
  have bound := P.defect (s := s) (by simp [s]) ((L.supp_pow n).trans (by simp [s])) loc
    _ yn (fun k => ∑ j, pitch (k j)) g act cost ha hb hab u v
  simp only [P.log_pow] at bound
  apply hn.not_ge
  linear_combination bound

end NonarchimedeanPrice

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
