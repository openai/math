module

public import OAI.NumberTheory.Langlands.Stock.Inert
public import OAI.NumberTheory.Langlands.Stock.Step
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # The inert criterion survives stepping -/

public section

namespace OAI.NumberTheory.Langlands.Stock.Step

variable {I : Type} {U : UFrame I} {H : I → Ac.{0}} [∀ i, Abel (H i)]
  [∀ i, Tensor (H i)] [∀ i, Measured (H i)] [∀ i, TensorMeasured (H i)]
  {S : I → Store.{0}} {W : ∀ i, Stock (H i) (S i)}
  [Serre.Available.{0}] {h : ∀ i, (W i).F.Scales 1} (R : Step U W h)

local notation "P" => U.ranked H
local notation "Q" => U.ranked fun i => C (W i)
local notation "G" => Step.functor U W h

theorem sub (X : (P).cat) (p : ∀ i, Sb (X.rep i)) :
    R.stock.F.sub ((P).sub X p) = (Q).sub (G X) (fun i => (W i).F.sub (p i)) :=
  (P).sendFamily_sub (Q) _ _ (U.pass_ranked _ h) X p

theorem inert (hw : ∀ i, (W i).Inert) : R.stock.Inert where
  faithful := R.scales.faithful_one
  replica {X} p {m n} hd := by
    classical
    obtain ⟨m, rfl⟩ := U.cls_surjective m
    obtain ⟨n, rfl⟩ := U.cls_surjective n
    obtain ⟨p, rfl⟩ := (Q).sub_surjective (G X) p
    ultra at hd
    let q : ∀ i, Sb (X.rep i) := fun i =>
      if hi : Disjoint ((S i).act (m i) ⊤) ((S i).act (n i) ⊤)
      then ((hw i).replica (p i) hi).choose else ⊥
    refine ⟨(P).sub X q, ?_⟩
    rw [R.sub]
    change dist _ _ ≤ dist ((R.ctrl.run (U.cls m)).wireSb _) ((R.ctrl.run (U.cls n)).wireSb _)
    rw [R.move_sub, R.move_sub, Sb.dist_eq, Sb.dist_eq]
    refine le_of_tendsto_of_tendsto
      ((U.ranked_transfers _).sbDist (G X) ..) ((U.ranked_transfers _).sbDist (G X) ..) ?_
    refine hd.mono fun i hi => ?_
    dsimp only [q]
    rw [dite_eq_left hi, ← Sb.dist_eq, ← Sb.dist_eq]
    exact ((hw i).replica (p i) hi).choose_spec

end OAI.NumberTheory.Langlands.Stock.Step
