module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Tail
public import OAI.NumberTheory.ABC.Cost.FocusSpec
import OAI.NumberTheory.ABC.Cost.RestoreTest

/-!
# One test: restoring and pricing

End of [WJ] §12.1. See `Restore.test_error` for the tensor identity describing either
test error, `Restore.route_res` for the restriction used to bound its price, and
`tailBound` for the key input.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice

open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost hiding Data

open Restore NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
  {p : ℕ} [Fact p.Prime] (r : d.Residue p)

private lemma isStack (z : d.Blocks) :
    IsStack d.minus d.plus (fun i t => (d.R i t).map r.red)
      (fun i j => (z i j).map r.red) (r.red ∘ d.stack z) := by
  intro a x i j y k e h
  rw [d.map_stack_apply]
  split_ifs <;> rfl

/-- General error bound with input probes P decoding to probes Q. -/
private lemma cheap_error (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n)
    {P Q : Fin σ.N → d.Alt → Matrix d.Row d.Col (ZMod p)}
    {U U' : d.X → ZMod p}
    (hU : IsStack d.minus d.plus (fun i t => (d.R i t).map r.red) P U)
    (hU' : IsStack d.minus d.plus (fun i t => (d.R i t).map r.red) Q U')
    (D : d.PlusN → Matrix ((Fin σ.n → r.B) × d.Row) ((Fin σ.n → r.V) × d.Row) (ZMod p))
    (hd : ∀ e i j, Robust σ.beta (D e) r.π (fun t => r.Fplus i t (e t)) (P i j) (Q i j)) :
    R.Cheap (d.layout.prod (.wire σ.scene.A σ.scene.T (Fin σ.n → r.B)))
      (act (feed r.Fminus) (readKernel D) U - tmul U' (wire (Fin σ.n → r.B) (ZMod p)))
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180) := by
  have hβ : 0 ≤ σ.beta := by unfold Scale.beta; positivity
  rw [test_error hU hU' hβ r.proj_minus r.proj_plus hd]
  have ht := tailBound d r R mid hw hn
  have ht1 := R.tmul' ht (R.wire σ.scene.A σ.scene.L d.MinusN)
  have ht2 := R.tmul' ht1 (R.wire σ.scene.M σ.scene.T d.PlusN)
  have ht3 := R.tmul' ht2 (R.wire σ.scene.M σ.scene.T d.Row)
  refine R.mono' (R.res' ht3 (route_res ..)) ?_
  simp only [Nat.card_eq_fintype_card, Data.P]
  exact le_of_eq (by abel)

/-- Section 12.1: there is a two-site test with cheap errors. -/
public theorem cheapTest
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n)
    (target : Fin σ.N) :
    HasTest R σ.scene.A σ.scene.T (Fin σ.n → r.B) (Fin σ.n → r.V) d.layout
      (r.red ∘ d.U target.val) (r.red ∘ d.C target)
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180) := by
  choose D hD using restoring_decoder r.decode target
  refine ⟨feed r.Fminus, readKernel D, ?_, ?_, ?_, ?_⟩
  -- Locality of the test kernels
  · intro x y hxy
    funext p v
    unfold feed
    rw [hxy.1.1 rfl]
  · intro x y hxy
    funext q v u
    unfold readKernel
    rw [hxy.1.2.2.2 rfl, hxy.2 rfl]
  -- On the old stack the ideal result is zero
  · have z : tmul (0 : d.X → ZMod p) (wire (Fin σ.n → r.B) (ZMod p)) = 0 := by
      funext x
      simp
    rw [← sub_zero (act _ _ _), ← z]
    refine cheap_error d r R mid hw hn (isStack d r (d.old target.val))
      (IsStack.zero _ _ _) D ?_
    intro e i j
    unfold Data.old
    split
    · rw [Matrix.map_sub (hf := r.red.map_sub)]
      exact (hD e).1 i j
    · rw [Matrix.map_zero (h := r.red.map_zero)]
      exact Robust.zero _ _
  -- On the singleton stack the ideal result is that same stack with a packet wire
  · have hc := isStack d r (d.spike target (d.probe target d.first))
    refine cheap_error d r R mid hw hn hc hc D ?_
    intro e i j
    unfold Data.spike
    split
    · next h => rw [h.1]; exact (hD e).2
    · rw [Matrix.map_zero (h := r.red.map_zero)]
      exact Robust.zero _ _

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
