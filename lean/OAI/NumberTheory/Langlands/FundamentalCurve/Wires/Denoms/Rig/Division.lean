module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig.Operators
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pooled

/-!
# Division on charts

Lifting binary division to the word pool. Dividend and denominator
need not be observable. If both are, so is the quotient. Also
residual test after payment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open _root_.CategoryTheory Shadow Context Function Scores Game
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {D : W.Denoms} (r : D.Rig) {c : Context G.Z}
  {a b U : Pattern G.Z}

namespace Rig

variable {d f : G.Z → G.Z → r.m.R}

theorem denom_mono {V} (h : r.g.Denom U d) (k : U ≤ V) :
    r.g.Denom V d :=
  h.imp_right fun ⟨_, e, a⟩ => ⟨_, e.trans k, a⟩

theorem denom_move (h : r.g.Denom U d) (p : r.P.Move) :
    r.g.Denom U (fun x y => r.m.move p (d x y)) := by
  rcases h with rfl|⟨_, e, w, _, a, b⟩
  · left; ext; exact map_one _
  · exact .inr ⟨_, e, w.move p, _, a, fun x y => by beta_reduce; rw [← b, r.good.move]⟩

variable [D.Laws]

theorem denom_shift (h : r.g.Denom U d) (u v) :
    r.g.Denom (U.shift u v) (fun x y => d (u * x) (v * y)) := by
  rcases h with rfl|⟨V, e, w, _, a, b⟩
  · left; rfl
  · exact .inr ⟨V.shift u v,
      ⟨fun _ h => e.1 h, fun _ =>
        mul_le_mul_of_nonneg_left (e.2 _) (TimeGroup.scale_pos _).le⟩,
      w, _, D.shift a u v, fun _ _ => b _ _⟩

theorem denom_flip (h : r.g.Denom U d) :
    r.g.Denom U.flip (fun x y => d y x) := by
  rcases h with rfl|⟨V, e, w, _, a, b⟩
  · left; rfl
  · exact .inr ⟨V.flip,
      ⟨fun _ h => e.1 h, fun _ =>
        mul_le_mul_of_nonneg_left (e.2 _) (TimeGroup.scale_pos _).le⟩,
      w, _, D.flip a, fun _ _ => b _ _⟩

variable [W.Laws]

theorem enlarge_denominator {v : r.P.Word}
    {d : G.Z → G.Z → Mor v.obj v.obj} (h : D.Has U d)
    (w : r.P.Word) (sub : v.rows ⊆ w.rows) :
    ∃ g, D.Has U g ∧ ∀ x y, r.F.put w (g x y) = r.F.put v (d x y) := by
  obtain ⟨Y, i, p, c, e⟩ := r.good.toSound.extend v w sub
  exact ⟨_, D.iso (D.amp h Y p) i.symm i (W.clear_inv c) c, fun _ _ => (e _).symm⟩

abbrev pairStage (p) := r.g.stage (two G.Z p)

/-- Binary pool background. -/
abbrev Back (p : Setoid (Fin 2)) (f : G.Z → G.Z → r.m.R) : Prop :=
  (r.pairStage p).Pooled (fun x => f (x 0) (x 1))

variable {p : Setoid (Fin 2)}

omit [D.Laws] [W.Laws] in
theorem eta_two (v : (two G.Z p).Pose) : ![v 0, v 1] = v :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

omit [D.Laws] [W.Laws] in
theorem back_chart (x : (r.pairStage p).Chart) : r.Back p (r.g.op₂ x) := by
  have e : (fun v : (two G.Z p).Pose => r.g.op₂ x (v 0) (v 1)) =
      (fun v => (r.pairStage p).read v x) :=
    funext (fun v => congrArg (fun u => (r.pairStage p).read u x) (eta_two v))
  unfold Back
  rw [e]
  exact ((r.pairStage p).seen x).pooled

omit [D.Laws] [W.Laws] in
theorem back_eval (h : r.Back ⊥ f) (i j : c.Label) :
    (r.g.stage c).Pooled (fun x => f (i.eval x) (j.eval x)) :=
  r.g.pooled_subst h (pair i j)

variable [G.LambdaRules] [A.Top]

theorem back_put (w : r.P.Word)
    {f : G.Z → G.Z → Mor w.obj w.obj} (h : D.Binary p f) :
    r.Back p (fun x y => r.F.put w (f x y)) :=
  ⟨_, (r.bg (c := two G.Z p) (by simp) w).mpr h⟩

theorem lift_back (h : r.Back p f) (J : Finset r.P.I) :
    ∃ (w : r.P.Word), J ⊆ w.rows ∧ ∃ g, D.Binary p g ∧
      ∀ x y, r.F.put w (g x y) = f x y := by
  classical
  obtain ⟨I, a⟩ := h
  obtain ⟨w, e⟩ := r.P.exists_word (I ∪ J)
  have sub : I ⊆ w.rows := by rw [e]; exact Finset.subset_union_left
  obtain ⟨b, hb, k⟩ := r.lift (c := two G.Z p) (by simp) w ((r.pairStage p).mono sub a)
  exact ⟨w, by rw [e]; exact Finset.subset_union_right, fun x y => b ![x, y],
    hb.congr (fun v => congrArg b (eta_two v).symm), fun x y => congrFun k ![x, y]⟩

variable [W.AmpPack]

/-- Division for any pool background. -/
theorem division (hf : r.Back p f) (hd : r.g.Denom U d) (ht : G.Soft r.s.nu U f) :
    ∃ q, r.Back p q ∧ ∀ x y, Pays (d x y) (f x y) (q x y) := by
  rcases hd with rfl|⟨V, h, v, _, a, b⟩
  · exact ⟨_, hf, fun _ _ => ⟨one_mul _, .inr isUnit_one⟩⟩
  obtain ⟨w, sub, f₀, h₀, e₀⟩ := r.lift_back hf v.rows
  obtain ⟨d₀, h₁, e₁⟩ := r.enlarge_denominator a w sub
  have ts : G.Soft W.score.nu V f₀ := by
    refine ((r.embed w).soft (f := f₀) (fun x y => h₀.rat ![x, y])).mp ?_
    exact (funext (fun x => funext (e₀ x))).symm ▸ ht.mono h
  obtain ⟨_, s, t⟩ := ts
  obtain ⟨q, k, j⟩ := h₀.division h₁ s t
  refine ⟨_, r.back_put w k, fun x y => ?_⟩
  rw [← e₀, ← b, ← e₁]
  refine ⟨by rw [← r.good.seq, j.seq], ?_⟩
  rcases (V.nonneg (x / y)).eq_or_lt with z|z
  · exact .inr (r.off_unit (.inr ⟨V, le_rfl, w, d₀, h₁, fun _ _ => rfl⟩) z.symm)
  · left; rw [j.zero x y z, r.good.toSound.zero]

/-- Division for chart sections. -/
theorem division_chart {f d : (r.pairStage p).Chart}
    (hd : r.g.Denom U (r.g.op₂ d)) (ht : G.Soft r.s.nu U (r.g.op₂ f)) :
    ∃ q, d * q = f ∧ ∀ x y, Pays (r.g.op₂ d x y) (r.g.op₂ f x y) (r.g.op₂ q x y) := by
  obtain ⟨z, a, b⟩ := r.division (r.back_chart f) hd ht
  obtain ⟨q, e, k⟩ := a.divide (f := f) (d := d) (fun v => by
    rw [← eta_two v]
    exact b _ _)
  exact ⟨q, e, fun x y => (show r.g.op₂ q x y = z x y from k ![x, y]) ▸ b x y⟩

omit [W.AmpPack] [W.Laws] [A.Top] in
/-- Residual contact test. -/
theorem pays_test (hd : r.g.Denom U d) {x y} {f q}
    (hf : r.s.rat f) (t : G.TestsAt r.s.nu (U + b) x y f)
    (k : x / y ∈ U.carrier → f = 0)
    (h : Pays (d x y) f q) :
    G.TestsAt r.s.nu b x y q := by
  by_cases e : x / y ∈ U.carrier
  · rw [h.zero (k e)]
    exact r.s.testsAt_zero ..
  obtain ⟨z, _, a, p⟩ := r.pole hd _ _ (U.of_notMem e)
  have eq : z * f = q := by rw [← h.mul, ← mul_assoc, a, one_mul]
  exact eq ▸ r.s.mul.swap.pay hf t k p

end Rig
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
