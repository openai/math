module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Receive
public import OAI.NumberTheory.Langlands.LatticeModifications.MoveScale

/-!
# Loading meromorphic seams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Wall Gale _root_.OAI.NumberTheory.Langlands.Witt Escape
open Rig (WI WR dep iDep Band voice)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft) (z : S.Timbre p) (b : l.Turn)

open scoped AtSea

local notation "Sea" => l.field.osc

variable {X : Sheet p}
local notation "Bay" => Band l X
local notation "ev" => voice l X

def ease (w : (Bay).B) (x : (Sea).WB) : (Bay).WB :=
  (Bay).tecla w * (Bay).incl.wb x

lemma ease_eval (w : (Bay).B) (x : (Sea).WB) (t) :
    (ev t).wb (ease w x) = (Sea).tecla ((ev t).app w) * x := by
  rw [ease, map_mul, Osc.Hom.wb_tecla, ← RingHom.comp_apply (ev t).wb,
    ← Osc.Hom.wb_comp, Osc.Hom.comp_incl, Osc.Hom.incl_osc, Osc.Hom.wb_id]
  rfl

lemma ease_bound {w : (Bay).B} {x : (Sea).WB} {t s d}
    (hx : ‖x‖ ≤ Real.exp (-s)) (hw : ‖(ev t).app w‖ ≤ Real.exp (s-d)) :
    ‖(ev t).wb (ease w x)‖ ≤ Real.exp (-d) := by
  rw [ease_eval]
  refine (norm_mul_le ..).trans ?_
  rw [Osc.norm_tecla]
  refine (mul_le_mul hw hx (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]; exact le_of_eq (congrArg _ (by ring))

lemma ease_one {w : (Bay).B} (x : (Sea).WB) {t} (hw : (ev t).app w = 1) :
    (ev t).wb (ease w x) = x := by rw [ease_eval, hw, map_one, one_mul]

open Gauge (Beat matrix)
local notation "pin" => Gauge S.n Unit

private lemma hallow
    {w : (Bay).B} {o s d} {δ : X.Pt → ℝ}
    {x : pin (Sea).WB} (hx : MatFamily.Pole (matrix (1 : pin (Sea).WB) - matrix x) (-s))
    (one : (ev o).app w = 1)
    (hw : ∀ t, ‖(ev t).app w‖ ≤ Real.exp (s-δ t))
    (pos : 0 < d) (low : ∀ t, d ≤ δ t) :
    ∃ y : pin (Bay).WB, Gauge.map (ev o).wb y = x ∧
      ∀ t, Beat 1 (Gauge.map (ev t).wb y) (δ t) := by
  let m : MatFamily S.n Unit (Bay).WB :=
    fun e => Matrix.of fun i j => ease w ((matrix (1 : pin (Sea).WB) - matrix x) e i j)
  have p (t e i j) : ‖(ev t).wb (m e i j)‖ ≤ Real.exp (-δ t) :=
    ease_bound (hx e i j) (hw t)
  have bound : MatFamily.Pole (matrix 1 - (matrix 1 - m)) (-d) := by
    rw [sub_sub_cancel]
    exact fun e i j => wb_bound _ _ fun t =>
      (p t e i j).trans (Real.exp_le_exp.mpr (neg_le_neg (low t)))
  obtain ⟨y, -, my⟩ := Gauge.Pole.one.perturb le_rfl pos bound
  have dev (t e i j) :
      (matrix (1 : pin (Sea).WB) - matrix (Gauge.map (ev t).wb y)) e i j = (ev t).wb (m e i j) := by
    rw [← map_one (Gauge.map (ev t).wb)]
    change (ev t).wb (matrix (1 : pin (Bay).WB) e i j) - (ev t).wb (matrix y e i j) = _
    rw [← map_sub, my, Pi.sub_apply, Matrix.sub_apply, sub_sub_cancel]
  refine ⟨y, ?_, fun t => Gauge.beat_of_matrix (pos.trans_le (low t)) Gauge.Pole.one ?_⟩
  · funext e; apply Units.ext; funext i j
    have : (matrix (1 : pin (Sea).WB) - matrix (Gauge.map (ev o).wb y)) e i j =
        (matrix (1 : pin (Sea).WB) - matrix x) e i j := by
      rw [dev]
      exact ease_one _ one
    simp only [Pi.sub_apply, Matrix.sub_apply] at this
    exact sub_right_inj.mp this
  · rw [add_zero]
    intro e i j
    rw [dev]
    exact p _ _ _ _

lemma load_seam
    {w : (Bay).B} {o s d} {δ : X.Pt → ℝ}
    {x : pin (Sea).WB} {c : pin (Bay).WB}
    (hx : Beat (Gauge.map (ev o).wb c) x s)
    (one : (ev o).app w = 1)
    (hw : ∀ t, ‖(ev t).app w‖ ≤ Real.exp (s-δ t))
    (pos : 0 < d) (low : ∀ t, d ≤ δ t) :
    ∃ y : pin (Bay).WB, Gauge.map (ev o).wb y = x ∧
      ∀ t, Beat (Gauge.map (ev t).wb c) (Gauge.map (ev t).wb y) (δ t) := by
  obtain ⟨v, h, g⟩ := hallow hx.small.1 one hw pos low
  refine ⟨v*c, by rw [map_mul, h, inv_mul_cancel_right], fun t => ?_⟩
  simpa only [one_mul, map_mul] using (g t).mul_right (Gauge.map (ev t).wb c)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
