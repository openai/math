module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Configure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-! Operator rules and denominator management for the framed game. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open _root_.CategoryTheory Shadow Context Function Scores Game
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {D : W.Denoms} (r : D.Rig) {c : Context G.Z}
  {a b U : Pattern G.Z}

namespace Rig

variable {α : Type}

theorem rank_scalar_sub {x y : k} (ne : x ≠ y) :
    r.s.rank (algebraMap k _ x - algebraMap k _ y) = 1 := by
  rw [← map_sub, r.s.rank_eq_one]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map _

/-- 1-close scalar functions are equal. -/
theorem scalar_close {x y : k} (h : r.s.rank (algebraMap k _ x - algebraMap k _ y) < 1) :
    x = y := by
  by_contra ne
  exact h.ne (r.rank_scalar_sub ne)

/-- Closedness of the scalar subalgebra under uniform rank limits. -/
theorem limit_scalar {f : ℕ → α → r.m.R} {h}
    (hf : ∀ n, f n ∈ (⊥ : Subalgebra k _))
    (lim : r.s.UnifRank f h) : h ∈ (⊥ : Subalgebra k _) := by
  obtain ⟨n, hn⟩ := lim.approx _ (half_pos one_pos)
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hf n)
  rw [← ha] at hn
  refine Algebra.mem_bot.mpr ⟨a, funext (fun x => r.s.eq_of_rk ?_)⟩
  intro ε he
  obtain ⟨m, hm⟩ := lim.approx _ (lt_min he (half_pos one_pos))
  obtain ⟨b, hb⟩ := Algebra.mem_bot.mp (hf m)
  rw [← hb] at hm
  obtain ⟨e, d⟩ := lt_min_iff.mp (hm x)
  have eq : a = b :=
    r.scalar_close ((r.s.rk_triangle _ _ _).trans_lt
      ((add_lt_add (hn x) ((r.s.rk_symm ..).trans_lt d)).trans_eq (add_halves _)))
  exact eq ▸ e

theorem inverse_scalar [Nonempty α] {f h : α → r.m.R}
    (hf : f ∈ (⊥ : Subalgebra k _)) (l : f * h = 1) :
    h ∈ (⊥ : Subalgebra k _) := by
  have := r.s.nontrivial
  obtain ⟨a, rfl⟩ := Algebra.mem_bot.mp hf
  have ne : a ≠ 0 := by rintro rfl; simp at l
  refine Algebra.mem_bot.mpr ⟨a⁻¹, ?_⟩
  calc
    _ = _ * 1 := (mul_one _).symm
    _ = h := by rw [← l, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ne, map_one, one_mul]

theorem pole [D.Laws]
    {d} (hd : r.g.Denom U d) (x y) (zero : U (x / y) = 0) :
    ∃ z, d x y * z = 1 ∧ z * d x y = 1 ∧ r.s.Pole U x y z := by
  rcases hd with rfl | ⟨V, h, w, g, hg, eq⟩
  · exact ⟨1, one_mul _, one_mul _, r.s.rat_one, fun _ => r.s.strictAt_one _,
      fun χ => le_trans (by rw [← EReal.neg_le_neg_iff]; simp [EReal.coe_ennreal_nonneg])
        (r.s.strict_one.ok (A.inc χ))⟩
  · obtain ⟨e, he, p⟩ := D.pole hg x y (le_antisymm ((h.2 _).trans_eq zero) (V.nonneg _))
    rw [← eq, ← he]
    have E := r.good.pres w
    refine ⟨r.F.put w e.inv, by rw [← r.good.seq, e.inv_hom, r.good.aid],
      by rw [← r.good.seq, e.hom_inv, r.good.aid], E.rat p.rat,
      fun k => E.strictAt (p.wandering k), fun χ => ?_⟩
    rw [nu, E.depth _ p.rat]
    exact (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (Ground.D_mono h.2 x y χ))).trans (p.depth χ)

theorem off_unit [D.Laws] {d} (hd : r.g.Denom U d) {x y} (zero : U (x / y) = 0) :
    IsUnit (d x y) :=
  let ⟨z, l, t, _⟩ := r.pole hd _ _ zero
  ⟨⟨_, z, l, t⟩, rfl⟩

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top]

theorem bounds {I} {f : c.Pose → r.m.R}
    (hf : f ∈ (r.g.stage c).bg I) :
    r.s.Covariant f ∧ r.s.Growth c f := by
  rw [← compatible_pi]
  by_cases p : 0 < c.n
  · obtain ⟨w, rfl⟩ := r.P.exists_word I
    obtain ⟨_, a, rfl⟩ := r.lift p w hf
    exact ⟨(r.embed w).compatible.mpr (compatible_pi.mpr a.covariant),
      ((r.good.pres w).growth a.rat).mpr a.growth⟩
  · rw [r.empty p] at hf
    obtain ⟨a, rfl⟩ := Algebra.mem_bot.mp hf
    exact ⟨Compatible.clear (r.s.clear_algebraMap a), Growth.clear (r.s.clear_algebraMap a)⟩

theorem inverse {I} {f h : c.Pose → r.m.R}
    (hf : f ∈ (r.g.stage c).bg I)
    (l : f * h = 1) (t : h * f = 1) (s : ∀ p, r.s.Strict (h p)) :
    h ∈ (r.g.stage c).bg I := by
  by_cases p : 0 < c.n
  · have k x : h x ∈ r.m.onWord I :=
      r.s.inv_mem (x := ⟨f x, h x, congrFun l x, congrFun t x⟩) ((r.g.stage c).valid hf x)
    obtain ⟨w, rfl⟩ := r.P.exists_word I
    obtain ⟨_, a, rfl⟩ := r.lift p w hf
    choose b eq using fun x => r.good.exists_put w (k x)
    rw [← funext eq] at l t s ⊢
    apply (r.bg p w).mpr
    refine a.inverse (fun x => ?_) (fun x => ?_) (fun x => (r.good.pres w).strict_iff.mp (s x))
    · apply r.good.inj w
      rw [r.good.seq, r.good.aid]
      exact congrFun t x
    · apply r.good.inj w
      rw [r.good.seq, r.good.aid]
      exact congrFun l x
  · rw [r.empty p] at hf ⊢
    exact r.inverse_scalar hf l

theorem operators : r.g.OperatorRules r.s where
  depth _ _ := rfl
  covariant h := (r.bounds h).1
  growth h := (r.bounds h).2
  unary {c I} i {x} h s := by
    obtain ⟨w, rfl⟩ := r.P.exists_word I
    obtain ⟨_, rfl⟩ := r.good.exists_put w h
    have a := (r.good.pres w).strict_iff.mp s
    simp_rw [(r.good.pres w).tr _ a.rat]
    exact (r.bg (Fin.pos i.leg) w).mpr (.unary i a)
  inverse := r.inverse
  lim {c I f h} hf lim k s g := by
    by_cases p : 0 < c.n
    · obtain ⟨w, rfl⟩ := r.P.exists_word I
      choose a ha ea using fun n => r.lift p w (hf n)
      choose b eb using fun x => r.good.exists_put w (k x)
      rw [← funext ea] at lim
      rw [← funext eb] at lim s g ⊢
      have ss x := (r.good.pres w).strict_iff.mp (s x)
      exact (r.bg p w).mpr (.limit a ha ((r.embed w).unifRank.mp lim) ss
        (((r.good.pres w).growth (fun x => (ss x).rat)).mp g))
    · rw [r.empty p] at hf ⊢
      exact r.limit_scalar hf lim
  pole := r.pole

theorem empty_chart {c} (h : ¬0 < c.n) :
    Bijective (algebraMap k (r.g.Chart c)) := by
  have := r.s.nontrivial
  refine ⟨(algebraMap k (r.g.Chart c)).injective, ?_⟩
  intro x
  obtain ⟨I, a⟩ := x.cover
  have b := (((r.g.stage c).mem_word ..).mp a).bg
  rw [r.empty h] at b
  obtain ⟨y, e⟩ := Algebra.mem_bot.mp b
  exact ⟨_, (r.g.stage c).values_injective (((r.g.stage c).values.commutes y).trans e)⟩

end Rig
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
