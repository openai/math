module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Ripe
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Variance
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.TurnTrace

/-!
# Joint comparison with a spectator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

open CategoryTheory.Langlands

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {I K : Type} [Fintype I] [Fintype K]
    {X : Block W f I} {Y : Block W f K}
    {R : ℝ} {d : I → M → ℝ} {g : K → M → ℝ}

/-- Gain at reference F from moving the rates, net of a marked drift times
mean(T). A uniform bound for arbitrary tests T. -/
def Fare (X : Block W f I) (d d' : I → M → ℝ) (R : ℝ)
    (F : Score (Sb X.out)) (Δ err : ℝ) : Prop :=
  ∀ T : Score (Sb X.out), T.L2 →
    earn (X.price d' R) F T - Δ * T.nmean - best (X.price d R) F ≤ err

variable {d' : I → M → ℝ} {g' : K → M → ℝ}
    [TensorExact C]

lemma fare_wire {σ} (e : X.Wire Y σ) (h : X.Fair d R) (h' : X.Fair d' R)
    (hd : ∀ i, d i = g (σ i)) (hd' : ∀ i, d' i = g' (σ i))
    {F} (hf : Score.Bounded F) {Δ err}
    (k : Y.Fare g g' R (e.out.score F) Δ err) :
    X.Fare d d' R F Δ err := by
  intro T ht
  rw [h.best_eq e hd hf rfl, ← e.out.rankHom.nmean_mapScore (by simp) T]
  exact le_trans (sub_le_sub (sub_le_sub
    ((h'.raw_wire e hd').earn_le (by simp) ht.l1 F) le_rfl) le_rfl)
    (k _ (ht.mapScore _))

variable [TensorMeasured D]

/-- Spectator prices alone, with a gain penalty measuring displacement
from the baseline optimizer. -/
private lemma solo (h : X.Fair d R) (h' : X.Fair d' R) {F} (hf : Score.Bounded F)
    (hr : X.Ripe d' R F) (Z : Stage f) (p : 0 < len D Z.out)
    {T : Score (Sb (X.out ⊗ₒ Z.out))} (ht : T.L2) :
    let m := post Z.out X.out
    let Q := plan (X.price d R) F
    earn ((X.right Z).price d' R) (m.mapScore F) T -
        best (X.price d R) F + T.nd2 (m.mapScore Q) ^ 2/4 ≤
      X.surprise d d' R F + 2 := by
  intro m Q
  have q : Q.L2 := (h.priceReg.bounded_plan hf).l2
  have a := (h'.right Z).priceReg.gap₂ (hf.mapScore m) ht (q.mapScore m)
  have b := (h'.raw_post Z).earn_le p q.l1 F
  unfold surprise
  linarith only [hr Z p,a,b]

private lemma absorb {v μ D : ℝ} (hv : 0 ≤ v) :
    D + √v * D + |μ| * D - D^2/4 ≤ 4*(1+v+μ^2) := by
  linarith only [sq_nonneg (D/4 - 2),sq_nonneg (D/4 - 2*√v),
    sq_nonneg (D/4 - 2*|μ|),sq_nonneg D,Real.sq_sqrt hv,sq_abs μ]

/-- Fixed-battery comparison. Same `v` for the two charges for
convenience; only the moved variance contributes to the error.
`X` includes the battery. -/
theorem fare_tensor {q : Params} (hq : q.Valid)
    (hs : Fintype.card I ≤ q.R ^ 2)
    (h : X.Fair d q.R) (h' : X.Fair d' q.R) {v μ Δ}
    (k : Y.Steady g q.R μ v) (k' : Y.Steady g' q.R (μ+Δ) v)
    {F : Score (Sb X.out)} (hf : F.InRange (-q.R) q.R)
    (hr : X.Ripe d' q.R F) (p : 0 < len D Y.out)
    {G : Score (Sb (X.out ⊗ₒ Y.out))} (hg : G.Bounded)
    (close : G.nd2 ((post Y.out X.out).mapScore F) ≤ 1) :
    (X.tensor Y).Fare (Sum.elim d g) (Sum.elim d' g') q.R G Δ
      (6 + 4*(v+μ^2) + X.surprise d d' q.R F) := by
  intro T ht
  let m := post Y.out X.out
  let Q := plan (X.price d q.R) F
  have q2 : Q.L2 := (h.priceReg.bounded_plan hf.bounded).l2
  have q' := q2.mapScore m
  -- Swap references and benchmark base at the padded Q.
  apply (sub_le_sub le_rfl
    ((h.tensor k.toFair).priceReg.earn_le hg q')).trans
  rw [sub_right_comm]
  refine (sub_le_sub (earn_sub_le _ _ ht q' hg.l2 (hf.l2.mapScore m)) le_rfl).trans ?_
  rw [h'.tensor_earn k'.toFair ht.l1]
  have solo := solo h h' hf.bounded hr Y.toStage p ht
  -- Base contribution of Y at Q is good by support.
  have floor := tensor_floor h k p q2.l1 (one_le_pow₀ hq.R_one)
    (h.plan_range hq hs hf).2 F
  -- Moved cost from Y controlled by distance to Q.
  have up := k'.distance X.toStage q2 ht
  rw [(k'.pad _).regular.gross_center _ ht.l1] at up
  have disp : μ * (T.nmean - (m.mapScore Q).nmean) ≤ |μ| * T.nd2 (m.mapScore Q) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (nmean_sub ht q') (abs_nonneg _)
  dsimp only at solo floor
  rw [show earn (X.price d q.R) F Q = best (X.price d q.R) F from rfl] at floor
  linarith only [solo,floor,up,disp,
    mul_le_mul_of_nonneg_left close (T.nd2_nonneg (m.mapScore Q)),
    absorb (μ := μ) (D := T.nd2 (m.mapScore Q)) k.nn]

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block
