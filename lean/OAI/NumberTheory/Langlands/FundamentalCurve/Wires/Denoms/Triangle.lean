module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Through
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig.Transport

/-!
# Triangle inequality

Chart computation behind `fc:topos:triangle`. We use the primal
orientation. The gate acts **after** the quotient; the seed operator
is the split piece after the inverse when off the plateau (not before
it as one may also arrange in the paper, using disjoint rows).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open _root_.CategoryTheory Shadow Context Function Scores Game
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {D : W.Denoms} (r : D.Rig) {c : Context G.Z}
  {a b U : Pattern G.Z}

variable {F : Pattern G.Z}

namespace Split

variable (g : D.Split F U a b) (i j k : c.Label)

/-- Split gate, left and right parts. -/
abbrev part (h : Mor g.Y g.Y) (x : c.Pose) : Mor g.X g.X :=
  W.score.tr (k.eval x) g.i ≫ₐ W.score.tr (j.eval x) h ≫ₐ W.score.tr (i.eval x) g.p

theorem parts_add [W.Laws] (x) :
    g.part i j k g.left x + g.part i j k g.right x =
    g.toGate.op (i.eval x) (k.eval x) := by
  unfold part Gate.op
  rw [← Mor.seq_add, ← Mor.add_seq, ← W.score.tr_add _ g.left_strict.rat g.right_strict.rat,
    g.add, W.score.tr_clear _ (W.clear_aid _), Mor.aid_seq]

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top]

theorem through_left :
    ∃ H, a.Envelope H ∧ D.Through i j H (g.part i j k g.left) := by
  obtain ⟨_, e, t⟩ := g.left_soft
  let S := two G.Z ⊥
  refine ⟨_, e, g.Y, g.X, _, _, _, Background.unary k g.i_strict, ?_,
    Background.clear (Fin.pos i.leg) (W.clear_aid _), t, ?_⟩
  · exact ((Background.unary (S.coord 1) g.left_strict).seq
      (Background.unary (S.coord 0) g.p_strict)).congr
        (fun _ => by rw [eval_coord, eval_coord])
  · intro x; rw [Mor.seq_aid]

theorem through_right :
    ∃ H, b.Envelope H ∧ D.Through j k H (g.part i j k g.right) := by
  obtain ⟨_, e, t⟩ := g.right_soft
  let S := two G.Z ⊥
  refine ⟨_, e, g.X, g.Y, _, _, _,
    Background.clear (Fin.pos i.leg) (W.clear_aid _), ?_, Background.unary i g.p_strict, t, ?_⟩
  · exact ((Background.unary (S.coord 1) g.i_strict).seq
      (Background.unary (S.coord 0) g.right_strict)).congr
        (fun _ => by rw [eval_coord, eval_coord])
  · intro x; rw [Mor.aid_seq, Mor.seq_assoc]

end Split

namespace Rig

variable [D.Laws] {X : W.C} (i j k : c.Label)

theorem seed_ratio (pos : 0 < W.size X)
    {d : G.Z → G.Z → Mor X X} (hd : D.Has U d) (l : c.Pose → Mor X X) :
    ∃ (t : r.Slot X) (s : c.Pose → r.m.R), (r.g.stage c).Accepted s ∧
      ∀ x, U (i.eval x / k.eval x) = 0 →
        s x * t.put (d (i.eval x) (k.eval x)) = t.put (l x) := by
  have h (x : c.Pose) : ∃ z, U (i.eval x / k.eval x) = 0 →
      d (i.eval x) (k.eval x) ≫ₐ z = l x := by
    by_cases e : U (i.eval x / k.eval x) = 0
    · obtain ⟨g, hg, _⟩ := D.pole hd _ _ e
      rw [← hg]
      exact ⟨g.inv ≫ₐ l x, fun _ => g.hom_inv_seq _⟩
    · exact ⟨0, fun a => (e a).elim⟩
  choose z hz using h
  obtain ⟨t, _, acc⟩ := r.seed pos z 1 ∅
  exact ⟨_, _, acc, fun x e =>
    (r.good.seq t.word _ _).symm.trans (congrArg t.put (hz x e))⟩

variable [W.Laws] [G.LambdaRules] [A.Top] [W.AmpPack]
  [D.Workshop] [Pattern.CylRules G.K]

theorem split (ha : a ≠ 0) (hb : b ≠ 0) (g : D.Split F U a b)
    {f : G.Z → G.Z → r.m.R} (hf : r.Back ⊥ f)
    (ht : G.Soft r.s.nu U f) {w : r.g.Chart c}
    (hw : ∀ x, r.g.read x w = f (i.eval x) (k.eval x))
    (v : r.g.Plan (pair i j)) (v' : r.g.Plan (pair j k)) :
    w ∈ (r.g.graphIdeal ⊥ a).map (r.g.map v) +
      (r.g.graphIdeal ⊥ b).map (r.g.map v') := by
  let l := g.part i j k g.left
  let h := g.part i j k g.right
  obtain ⟨t, s, acc, ratio⟩ := r.seed_ratio i k g.pos g.has l
  obtain ⟨q, hq, pay⟩ := r.division hf (r.denom_put g.has t) ht
  let q₁ (x : c.Pose) := q (i.eval x) (k.eval x)
  have p : (r.g.stage c).Pooled q₁ := r.back_eval hq i k
  let L x := t.put (l x) * q₁ x
  let H x := t.put (h x) * q₁ x
  let N x := r.g.read x w
  have accN : (r.g.stage c).Accepted N := ((r.g.stage c).seen w).accepted
  have sum : L + H = N := by
    funext x
    have a : t.put (l x) + t.put (h x) = t.put (g.toGate.op (i.eval x) (k.eval x)) :=
      (r.good.add t.word _ _).symm.trans (congrArg t.put (g.parts_add i j k x))
    change t.put (l x) * _ + t.put (h x) * _ = r.g.read x w
    rw [← add_mul, a, hw]
    exact (pay _ _).mul
  have left : (r.g.stage c).Accepted L := by
    have e : L = s * N := by
      funext x
      let y := i.eval x
      let z := k.eval x
      change t.put (l x) * q y z = s x * r.g.read x w
      rw [hw]
      rcases (U.nonneg (y / z)).eq_or_lt with a|a
      · rw [← ratio x a.symm, mul_assoc]
        exact congrArg (s x * ·) (pay y z).mul
      · have k₀ := (ht.tests y z).zero a
        change _ = s x * f y z
        rw [(pay y z).zero k₀, k₀, mul_zero, mul_zero]
    rw [e]; exact acc.mul accN
  have right : (r.g.stage c).Accepted H := by
    simpa only [← sum, add_sub_cancel_left] using accN.sub left
  obtain ⟨d, md, ed⟩ := r.through_mem ha (g.through_left i j k) t v p left
  obtain ⟨e, me, ee⟩ := r.through_mem hb (g.through_right i j k) t v' p right
  refine Submodule.mem_sup.mpr ⟨d, md, e, me, Stage.Chart.ext (fun x => ?_)⟩
  change r.g.read x (d + e) = _
  rw [map_add, ed, ee]
  exact congrFun sum x

theorem triangle {d} (h : a.Triangle b d)
    (v : r.g.Plan (pair i j)) (v' : r.g.Plan (pair j k)) (u : r.g.Plan (pair i k)) :
    (r.g.graphIdeal ⊥ d).map (r.g.map u) ≤
      (r.g.graphIdeal ⊥ a).map (r.g.map v) +
      (r.g.graphIdeal ⊥ b).map (r.g.map v') := by
  by_cases ha : a = 0
  · simp [ha, r.zero, Ideal.map_top]
  by_cases hb : b = 0
  · simp [hb, r.zero, Ideal.map_top]
  apply Ideal.map_le_iff_le_comap.mpr
  intro f hf
  obtain ⟨_, e, t⟩ := r.mem.mp hf
  obtain ⟨_, p, m, n⟩ := e.profile_between
  obtain ⟨_, p₂, m₂, n₂⟩ := n.profile_between
  obtain ⟨g⟩ := Workshop.split (D := D) h ha hb m.margin p m₂.margin p₂
  let s := (r.g.subst _).wireMove u
  refine r.split i j k ha hb g (f := fun x y => r.m.move s (r.g.op₂ f x y))
    ((r.back_chart f).move s) ?_ (r.read_pair u f) v v'
  exact ⟨_, n₂, ((r.embed_move s).tests (fun x y => (r.op_strict f x y).rat)).mpr t⟩

end Rig
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
