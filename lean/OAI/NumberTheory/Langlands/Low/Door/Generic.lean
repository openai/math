module

public import OAI.NumberTheory.Langlands.Low.Door.Step
public import OAI.NumberTheory.Langlands.Low.Generic

/-!
# Generic recognition

A generic cut is recognized if every finite-window reduction is. This
can also be tested with sublinear errors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [LengthComplete C] [Subsingleton (Eval C)]
namespace Door

variable {D : Cloud} [D.Central] {F : TFun D.N (FB C)}
  (L : Door D F) {d : ℝ} {X Y : D.N}

open Filter Topology

def GenOn (u : Sb (gen C (F X))) : Prop :=
  ∀ (d : ℝ) (hd : 0 < d), L.On hd (genRed d u)

def miss (u : Sb (gen C (F X))) (hd : 0 < d) :=
  Metric.infDist (genRed d u) {v | L.On hd v}

lemma miss_le (u : Sb (gen C (F X))) {hd : 0 < d} {v : Sb (win d (F X))}
    (hv : L.On hd v) :
    L.miss u hd ≤ dist (genRed d u) v :=
  Metric.infDist_le_dist_of_mem hv

omit [GenericKit] [Wires.ExtensionKit] in
lemma dist_slice {A : Ac} [Abel A] [Measured A] {X Y Z : A}
    (i : Mor X Y) (p : Mor Y Z) (hi : i.Monic) (h : i.range = p.ker) (u v : Sb Y) :
    dist (p.push u) (p.push v) + dist (i.pull u) (i.pull v) ≤ dist u v := by
  have sum (u : Sb Y) : rk (p.push u) + rk (i.pull u) = rk u := by
    rw [Sb.rk_eq, Sb.rk_eq, ← Length.sb_push_monic _ hi (i.pull u), Mor.push_pull, h,
      Length.sb_push_add, Sb.rk_eq]
  have g (u v : Sb Y) : gap (p.push u) (p.push v) + gap (i.pull u) (i.pull v) ≤ gap u v := by
    rw [gap, gap, gap, ← Mor.pull_inf, sub_add_sub_comm, sum, ← sum (u ⊓ v)]
    exact sub_le_sub_left (add_le_add_left (rk_mono
      (le_inf (p.push_mono inf_le_left) (p.push_mono inf_le_right))) _) _
  exact (add_add_add_comm ..).trans_le (add_le_add (g u v) (g v u))

lemma miss_add (u : Sb (gen C (F X))) {c} (hc : 0 < c) (hd : 0 < d) :
    L.miss u hd + L.miss u hc ≤ L.miss u (add_pos hd hc) := by
  refine (Metric.le_infDist ?_).mpr ?_
  · exact ⟨_,L.on_top (add_pos hd hc) X⟩
  intro v hv
  change L.On (add_pos hd hc) v at hv
  have le₁ : d ≤ d+c := by linarith
  have le₂ : c ≤ d+c := by linarith
  refine (add_le_add (L.miss_le u (hv.down_push hd le₁)) (L.miss_le u (hv.up_pull hc le₂))).trans ?_
  rw [← genRed_down u le₁, ← genRed_up u le₂]
  refine dist_slice _ _ (monic_up _ _) ?_ _ _
  rw [← (epic_down _ le₂).range_seq, down_up, add_sub_cancel_right, (exact_tau_down _ le₁).range]

lemma miss_iter (u : Sb (gen C (F X))) (hd : 0 < d) (n : ℕ) :
    (n + 1 : ℝ) * L.miss u hd ≤ L.miss u (d := (n+1)*d) (by positivity) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simpa only [Nat.cast_succ, add_mul, one_mul] using
      (add_le_add_left ih (L.miss u hd)).trans (L.miss_add u hd _)

lemma genOn_of_near [LengthComplete D.C] {u : Sb (gen C (F X))}
    (v : ∀ d, Sb (win d (F X))) (hv : ∀ d hd, L.On hd (v d))
    (ht : Tendsto (fun d => dist (genRed d u) (v d) / d) atTop (𝓝 0)) :
    L.GenOn u := by
  intro d hd
  apply ((L.closed_on hd X).mem_iff_infDist_zero ⟨_,L.on_top hd X⟩).mpr
  apply le_antisymm _ Metric.infDist_nonneg
  suffices L.miss u hd / d ≤ 0 by simpa [miss, div_le_iff₀ hd] using this
  have he : Tendsto (fun n : ℕ => ((n : ℝ)+1)*d) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hd
  refine ge_of_tendsto (ht.comp he) (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply, ← mul_div_mul_left (L.miss u hd) d
    (show ((n : ℝ)+1) ≠ 0 by positivity)]
  exact div_le_div_of_nonneg_right
    ((L.miss_iter u hd n).trans (L.miss_le u (hv _ _))) (by positivity)

end Door
end OAI.NumberTheory.Langlands.Low
