module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# Compressing prices onto fixed channels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

namespace Camera
variable (a : Camera U Λ H)

open scoped Matrix
variable {c : Col}

open Classical in
def wire (w i) : M.Rect (a.slot w i) w.channel :=
  Matrix.of fun j k =>
    let h := keys (a.row i).s w j
    if k.1 = h.1 then a.band i h.2 k.2 • (1 : M.Mat) else 0

lemma wire_vec (i) (x : M.Probe w.channel) :
    (a.wire w i).mulVec x = signal (a.row i) (a.band i) w x := by
  classical
  funext j
  have e (k : Fin 2) : ∑ h, a.wire w i j (h,k) * x (h,k) =
      let z := keys (a.row i).s w j
      a.band i z.2 k • x (z.1,k) := by
    simp [wire,ite_mul]
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [e]
  rfl

def pot {i} (K : a.quay w c i) : M.Sq w.channel :=
  M.sandwich (a.wire w i)ᴴ ((a.drum w c i).cash K)

lemma ticket (t : Angle M U w) (x) (i) (K : a.quay w c i) :
    (a.play t.beam c i).deg K (probe 0 x) =
    M.eval (a.pot K) (M.square (t.probe i x)) := by
  rw [a.score,price,aim,M.focus_probe]
  have e : (a.wire w i).mulVec (t.probe i x) = a.frame t.beam i x := a.wire_vec ..
  rw [← e,M.square_mulVec,M.eval_sandwich]
  rfl

lemma still_tip (r : Phase M w) (x i) (K : a.quay w c i) :
    (a.play (still U r).beam c i).deg K (probe 0 x) =
    M.eval (a.pot K) (M.square (Phase.probe r x)) := by
  rw [a.ticket]
  rw [show (still U r).probe i x = Phase.probe r x from funext fun _ => one_smul ℝ _]

variable [DecidableEq w.channel]

lemma tip (t : Angle M U w) (j : w.channel) (i) (K : a.quay w c i) :
    (a.play t.beam c i).deg K (probe 0 (Pi.single j 1)) =
    (t.scale i j.1)^2 * M.eval (a.pot K) (M.square (M.basis j)) := by
  have e : M.square (t.probe i (Pi.single j 1)) =
      (t.scale i j.1)^2 • M.square (M.basis j) := by
    ext k l : 2
    by_cases h : k = j <;> by_cases g : l = j <;>
      simp [h,g,Drift.probe,Phase.probe,ModeAlg.basis,pow_two,smul_smul]
  rw [a.ticket,e,map_smul,smul_eq_mul]

lemma eye_price (t : Angle M U w) (i) (K : a.quay w c i) :
    (a.play t.beam c i).deg K 1 =
    ∑ j, (a.play t.beam c i).deg K (probe 0 (Pi.single j 1)) := by
  simp only [a.score,price,aim,M.focus_probe,Frame.focus_eye,map_sum]

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
