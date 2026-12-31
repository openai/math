module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel.Circuit
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBankPad
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cross
import OAI.NumberTheory.Langlands.ULPlan.SubPart
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Scoring an accelerated run
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel

open scoped Ac
open DG _root_.CategoryTheory Filter Topology BUP

variable {I : Type} {U : UFrame I} {A : I → Ac.{0}}
  [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [∀ i, TensorMeasured (A i)]
variable [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
  {s : Format} {b : Base (U.ranked A).cat}

variable {x : Station b s} {d : ∀ i, Device (A i) s (C i).triCat}
variable {a : Accel x K d} {ψ : ∀ i, (C i).triCat → ℝ}

local notation "P" => U.ranked A

namespace Circuit

lemma amp_step (X Y B : (P).cat) (w : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i)) :
    amp B ((P).sub (X ⊗ₒ Y) w) =
      (P).sub (X ⊗ₒ B ⊗ₒ Y) fun i => amp (B.rep i) (w i) := by
  rw [amp, Pair.cross_hom, ← rep_left, ← (P).map_tBraid_hom, ← (P).map_tAssoc_inv,
    ← (P).map_tAssoc_hom, ← (P).map_whiskerRight, ← (P).map_seq, ← (P).map_seq,
    ← (P).sub_push]
  rfl

variable (c : Circuit a ψ)

lemma enter_sub (v : (P).cat) (w : ∀ i, Sb (v.rep i)) :
    (c.enter v).hom.push ((x.real.seq c.loc).sub ((P).sub v w)) =
      c.q.sub _ fun i => ((d i).engine.real.seq (c.f i).loc).sub (w i) := by
  rw [← (P).range_incl,
    (x.real.seq c.loc).sub_range_of_monic ((P).incl_monic v w), ← Mor.range_seq]
  change (c.loc.map (x.real.map ((P).map _ _ _)) ≫ₐ _).range = _
  rw [c.enter_nat, (c.enter _).hom_epic.range_seq, ← c.q.sub_range]
  rfl

namespace Live

variable {c} (l : c.Live) (v : (U.ranked A).cat)
    (w : ∀ i, Sb (x.box.rep i ⊗ₒ v.rep i))

lemma internal :
    l.run.cable.internalCut ((P).sub (x.box ⊗ₒ v) w) =
      c.q.sub (c.outlet v) fun i => (c.f i).internalCut (w i) := by
  change (c.cross v).hom.push ((x.real.seq c.loc).sub (amp c.bat _)) = _
  rw [cross_hom, amp_step, Mor.seq_push, c.enter_sub, ← c.q.sub_push]
  rfl

lemma literal :
    l.run.cable.literalCut ((P).sub (x.box ⊗ₒ v) w) =
      c.q.sub (c.outlet v) fun i => (c.f i).literalCut (w i) := by
  change c.raw.sub (padL c.bat _) = _
  rw [← rep_padL]
  exact (P).sendFamily_sub c.q _ _ c.focus _ _

lemma score :
    Tendsto (fun i => (c.f i).score (w i)) U.f
      (𝓝 (l.run.score ((P).sub (x.box ⊗ₒ v) w))) := by
  rw [Run.score, Cable.score, l.internal, l.literal]
  exact (U.ranked_transfers _).sbDist (c.outlet v) _ _

lemma amplify (B : (P).cat) (V : Sb (x.box ⊗ₒ v)) (h : len _ B = 1) :
    l.run.score (amp B V) = l.run.score V := by
  obtain ⟨w, rfl⟩ := (P).sub_surjective _ V
  rw [amp_step]
  apply tendsto_nhds_unique (l.score _ _)
  have t := (U.ranked_transfers A B).mul (l.score _ w)
  rw [h, one_mul] at t
  exact t.congr (fun i => ((c.sound i).amplify (B.rep i) _).symm)

end Live
end Circuit
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel
