module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.LetterMove
public import OAI.ArithmeticGeometry.Langlands.Adic.Drift.Trial.TrialTest

/-!
Reading the projected letters from analytic coordinates of the tilt.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe

open ArithmeticGeometry.Langlands

open MT WChip Adic Thread

variable {p : ℕ} [Fact p.Prime]

lemma root_coord (k : ℕ) (x : unitBall (Tilt p (Cp p))) :
    (root p k x : Cp p) = x.val.val k := by
  let F := AG.pfrobEquiv (unitBall (Tilt p (Cp p))) p
  let y := (F ^ (-(k:ℤ))) x
  have e : y ^ (p ^ k) = x := by
    rw [← Witt.pfrobEquiv_pow_apply]
    change (F ^ k) ((F ^ (-(k:ℤ))) x) = x
    rw [zpow_neg, zpow_natCast]
    exact (F ^ k).apply_symm_apply x
  change y.val.val 0 = _
  have h : (y.val ^ (p ^ k)) = x.val := congrArg Subtype.val e
  rw [← h, Tilt.val_pow]
  exact (by simpa using (y.val.val_pow_p_pow k 0).symm)

variable {Ω : Type} {d : Drift p} (q : d.Trial) (P : Probe Ω d)

public lemma read (a : P.J) (b : P.I) :
    Scroll q.R q.τ (fun i => P.coeff (q.pt i) a b) := by
  intro k n
  let g (x) := root p k ((P.coeff x a b).coeff n)
  let f (x) := Ball.proj p 1 (g x)
  have h : (fun x => (g x : Cp p)) ∈ d.T.R := by
    simp only [g,root_coord]
    exact P.analytic ..
  refine ⟨⟨(fun i => g (q.pt i)),q.mem h, fun _ _ => rfl⟩, ?_⟩
  let : TopologicalSpace (Ball p 1) := ⊥
  let : DiscreteTopology (Ball p 1) := ⟨rfl⟩
  have c : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have v := (d.T.uc h).continuous.continuousAt (x := x)
    apply continuousAt_const (y := f x) |>.congr
    filter_upwards [v (Metric.ball_mem_nhds _ (pRad_pos p ↑(1:ℕ)))] with y hy
    symm
    apply (Ball.eq_iff Nat.zero_lt_one).mpr
    exact (show ‖(g y : Cp p) - g x‖ ≤ _ from (dist_eq_norm ..).symm.trans_le hy.le)
  refine ((q.compact.insert q.c).image c).finite_of_discrete.subset ?_
  rintro _ ⟨i,hi,rfl⟩
  refine ⟨q.pt i,?_,rfl⟩
  rcases i with (_ | i | i)
  · exact Or.inl rfl
  · exact Or.inr i.prop
  · exact (lt_irrefl (0:ℝ) hi).elim

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe
