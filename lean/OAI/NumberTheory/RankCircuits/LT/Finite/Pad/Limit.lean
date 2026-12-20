module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Pin

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Surface
open GL2 Amp

variable {C : Carpet K s} (S : Surface C) {f : GL2 (Ade K) → ℂ}

def head (x : C.grid) : C.grid := curl _ (C.entry x 0 1)

@[fun_prop] lemma continuous_head : Continuous (head (C := C)) := by
  rw [continuous_induced_rng]
  simp only [Function.comp_def, head, curl]
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp
  all_goals try exact continuous_const
  exact continuous_subtype_val.matrix_elem _ _

lemma head_add (x y : C.grid) : head (x+y) = head x + head y := by
  apply Subtype.ext
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [head,curl]

lemma clear (x : C.grid) : (x - head x).val 0 1 = 0 := by
  simp [head,curl]

lemma eval_whit (hf : Continuous f)
    (he : ∀ z g, f (upper z * g) = Ade.ψ z * f g) :
    S.W f = flat C.grid (fun x => f (S.aim (x - head x))) := by
  have ht : Tilt (pitch s) (fun x => S.col (head x) (x - head x)) (fun x => x) :=
    (S.tilt_col (.of_add head_add)
      (.of_add (F := fun x => x - head x) (by
        intro x y; rw [head_add]; abel))).change_linear fun x => by abel
  rw [eval _ hf, ← ht.eval C.contract (by fun_prop) (fun y => ⟨y,rfl⟩) (by fun_prop)]
  refine flat_congr fun x => ?_
  have hχ : S.χ (x - head x) = 1 := by simp [χ,clear]
  rw [aim_col,χ_col,hχ,mul_one]
  have e (g) : f (S.aim (head x) * g) = S.χ (head x) * f g := by
    rw [aim, χ_chart, head, chart_curl, Bin.postG_upper, he, upper_b, Bin.ψ_def]
  rw [e, ← mul_assoc, mul_comm (star _), χ_unit, one_mul]

variable (seq : ℕ → Surface C)
    (ht : Tendsto (fun n => (seq n).u.val) atTop (𝓝 0))

include ht

lemma tail_tends (x : C.grid) :
    Tendsto (fun z => (seq z.1).chart (z.2 - head z.2)) (atTop ×ˢ 𝓝 x) (𝓝 1) := by
  have hc : Continuous (fun x : C.grid => (x - head x).val) :=
    continuous_subtype_val.comp (continuous_id'.sub continuous_head)
  have ha : Tendsto (fun z => (seq z.1).u.val) (atTop ×ˢ 𝓝 x) (𝓝 0) :=
    ht.comp tendsto_fst
  have hb (i j) : Tendsto (fun z : ℕ × C.grid => (z.2 - head z.2).val i j) (atTop ×ˢ 𝓝 x)
      (𝓝 ((x - head x).val i j)) :=
    ((hc.matrix_elem i j).tendsto x).comp tendsto_snd
  rw [openEmbedding_mat.isInducing.tendsto_nhds_iff]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Function.comp_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      mat_00, mat_01, mat_10, mat_11, one_a, one_b, one_c, one_d, chart_entries]
  · simpa using (ha.mul (hb 0 0)).const_add 1
  · simp [clear]
  · simpa using (ha.pow 3).mul (hb 1 0)
  · simpa using (ha.mul (hb 1 1)).const_add 1

lemma pads : Pads (s : Set Nat.Primes)ᶜ (fun n => (seq n).W) where
  pad n := (seq n).pad
  limit := by
    intro f hf he
    simp only [eval_whit _ hf he]
    rw [← flat_const (X := C.grid) (f 1)]
    refine flat_tendsto (by intro; fun_prop) continuous_const fun x => ?_
    apply (hf.tendsto _).comp
    have h := (Bin.continuous_postG.tendsto _).comp (tail_tends seq ht x)
    rw [map_one] at h
    exact h

end Surface

end Pad

end OAI.NumberTheory.RankCircuits.LT
