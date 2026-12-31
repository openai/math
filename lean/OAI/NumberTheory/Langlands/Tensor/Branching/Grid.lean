module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Step
public import Mathlib.Analysis.Normed.Lp.PiLp
import OAI.NumberTheory.Langlands.Tensor.Branching.Flatten

/-!
# Efron–Stein inequality on the power grid

The CAT quadrilateral inequality summed over the grid shows that total
squared gap defect on diagonals is at least the total defect on edges.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching.Grid

open Finset

variable {K X I S : Type}

public abbrev ArraySpace (I X : Type) := PiLp 2 (fun _ : I => X)
public abbrev State (I S : Type) := I → S × S

@[expose] public def slice [DecidableEq I] (i : I) (x : ArraySpace I X) (u : X) :
    ArraySpace I X :=
  WithLp.toLp 2 (fun j => if j = i then u else x j)

@[expose] public def base (a : S → X) (s : State I S) : ArraySpace I X :=
  WithLp.toLp 2 (fun i => a (s i).1)

@[expose] public def tip (a : S → X) (s : State I S) : ArraySpace I X :=
  WithLp.toLp 2 (fun i => a (s i).2)

@[expose] public def loss [Field K] [PseudoMetricSpace X]
    (q : Price X K) (τ : Tariff K) (x y : X) :=
  dist x y ^ 2 - q.gap τ x y ^ 2

public theorem dist_sq [PseudoMetricSpace X] [Fintype I] (x y : ArraySpace I X) :
    dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num)]
  norm_num
  rw [←Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact sum_nonneg fun _ _ => sq_nonneg _

variable [DecidableEq I]

public theorem slice_dist [PseudoMetricSpace X] [Fintype I]
    (i : I) (x : ArraySpace I X) (u v : X) :
    dist (slice i x u) (slice i x v) = dist u v := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq,sum_eq_single i]
  · simp [slice]
  · intro j _ h; simp [slice,h]
  · simp

private def turn (r : Finset I) : Equiv.Perm (State I S) :=
  let f (s : State I S) i := if i ∈ r then (s i).swap else s i
  have h : Function.Involutive f := by
    intro s; ext i <;> by_cases h : i ∈ r <;> simp [f,h]
  ⟨f,f,h,h⟩

private theorem turn_apply (r : Finset I) (s : State I S) (i : I) :
    turn r s i = if i ∈ r then (s i).swap else s i := rfl

private theorem cube [Fintype I] [Fintype S]
    {Z : Type} [MetricSpace Z] [CAT Z] (f : State I S → Z) (r : Finset I) :
    ∑ s, dist (f s) (f (turn r s)) ^ 2 ≤
      ∑ i ∈ r, ∑ s, dist (f s) (f (turn {i} s)) ^ 2 := by
  let d (r : Finset I) s := dist (f s) (f (turn r s)) ^ 2
  change ∑ s, d r s ≤ ∑ i ∈ r, ∑ s, d {i} s
  induction r using Finset.induction with
  | empty =>
    have t (s : State I S) : turn ∅ s = s := by ext; all_goals simp [turn_apply]
    simp [d,t]
  | @insert i r hi ih =>
    rw [sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have step (s : State I S) :
        d (insert i r) s + d (insert i r) (turn {i} s) ≤
          d r s + d r (turn {i} s) + d {i} s + d {i} (turn r s) := by
      have ta : turn (insert i r) (turn {i} s) = turn r s := by
        funext j
        rcases eq_or_ne j i with rfl|h
        · simp [turn_apply,hi]
        · simp [turn_apply,h]
      have tb : turn r (turn {i} s) = turn (insert i r) s := by
        funext j
        rcases eq_or_ne j i with rfl|h
        · simp [turn_apply,hi]
        · simp [turn_apply,h]
      have tc : turn {i} (turn r s) = turn (insert i r) s := by
        funext j
        rcases eq_or_ne j i with rfl|h
        · simp [turn_apply,hi]
        · simp [turn_apply,h]
      unfold d
      rw [ta,tb,tc,dist_comm (f (turn r s))]
      refine (CAT.quad ..).trans ?_
      linear_combination sq_nonneg (dist (f s) (f (turn {i} s)) -
        dist (f (turn (insert i r) s)) (f (turn r s)))
    have h := sum_le_sum (s:=univ) fun s _ => step s
    simp only [sum_add_distrib, Equiv.sum_comp] at h
    linarith

private def swap (i : I) : Equiv.Perm (State I S × (S × S)) :=
  let f (p : State I S × (S × S)) := (Function.update p.1 i p.2,p.1 i)
  have h : Function.Involutive f := by
    intro p
    simp [f]
  ⟨f,f,h,h⟩

variable [Fintype I] [Fintype S]

private theorem reindex (a : S → X) (i : I) (D : ArraySpace I X → ArraySpace I X → ℝ) :
    ∑ s : State I S, ∑ u : S×S,
      D (slice i (base a s) (a u.1)) (slice i (base a s) (a u.2)) =
      Fintype.card (S×S) * ∑ s, D (base a s) (base a (turn {i} s)) := by
  rw [mul_sum]
  have h (s : State I S) :
      (Fintype.card (S×S) : ℝ) * D (base a s) (base a (turn {i} s)) =
      ∑ _ : S×S, D (base a s) (base a (turn {i} s)) := by simp
  simp_rw [h]
  rw [←Fintype.sum_prod_type',←Fintype.sum_prod_type']
  refine Fintype.sum_equiv (swap i) _ _ fun ⟨s,u⟩ => ?_
  change D _ _ = D (base a (Function.update s i u))
    (base a (turn {i} (Function.update s i u)))
  congr 1 <;> ext j <;> by_cases hj : j = i <;> simp [hj,slice,base,turn_apply]

public theorem diagonal [Field K] [PseudoMetricSpace X] [Nonempty X]
    [CurvatureAPI] [ExtensionAPI]
    {τ : Tariff K} {q : Price (ArraySpace I X) K}
    (hq : q.Law τ) (hna : τ.side = 0) (a : S → X) :
    ∑ i, ∑ s, ∑ u : S×S,
      loss q τ (slice i (base a s) (a u.1)) (slice i (base a s) (a u.2)) ≤
      Fintype.card (S×S) * ∑ s, loss q τ (base a s) (tip a s) := by
  simp_rw [reindex]
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [loss,sum_sub_distrib]
  apply sub_le_sub
  · rw [sum_comm]
    apply le_of_eq
    refine sum_congr rfl fun s _ => ?_
    rw [dist_sq (base a s) (tip a s)]
    refine sum_congr rfl fun i _ => ?_
    rw [dist_sq,sum_eq_single i]
    · simp [tip,base,turn_apply]
    · intro j _ hj; simp [base,turn_apply,hj]
    · simp
  · have : Nonempty (ArraySpace I X) :=
      ⟨WithLp.toLp 2 (fun _ => Classical.ofNonempty)⟩
    obtain ⟨Z,_,_,hg,p,hp,f,hf⟩ := hq.extension hna
    let := cat hg hp hna
    have t (s : State I S) : tip a s = base a (turn univ s) := by
      ext i; simp [tip,base,turn_apply]
    simp_rw [t,←hf, Price.along_gap,hp.gap_eq]
    exact cube (fun s => f (base a s)) univ

end OAI.NumberTheory.Langlands.Tensor.Branching.Grid
