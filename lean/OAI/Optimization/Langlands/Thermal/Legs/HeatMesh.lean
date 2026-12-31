module

public import OAI.Optimization.Langlands.Thermal.Heat
public import OAI.NumberTheory.Langlands.FlagChain

/-!
# Finite price mesh

Grade from high levels downward. Testing the lower envelope by a
staircase shows that heat ≤ the sum of grade-root masses after
subtracting each upper level from the scores.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace OAI.Optimization.Langlands.Thermal.Legs

open NumberTheory.Langlands

variable {C : Climate} {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {F G : Legs C L} {z : ℝ}

theorem price_diff_le (h : ∀ l, F.X l ≤ G.X l)
    (z : ℝ) {x y : L} (he : x ≤ y) :
    G.price z y - G.price z x ≤ F.price z y - F.price z x := by
  have r : G.μ none y - G.μ none x ≤ F.μ none y - F.μ none x :=
    mass_inc_neg (neg_nonpos.mpr (inv_nonneg.mpr C.rpos.le))
      (F.bounded none) (G.bounded none) (h none) he
  have θ : F.out y - F.out x ≤ G.out y - G.out x := by
    simp only [out, ← Finset.expect_sub_distrib]
    exact av_mono fun i => mass_inc_pos (inv_nonneg.mpr C.θpos.le)
      (F.bounded _) (G.bounded _) (h (some i)) he
  unfold price
  linear_combination Real.exp (z / C.r) * r + Real.exp (-z / C.θ) * θ

theorem Wins.bot_of_le (w : G.Wins z ⊥) (h : ∀ l, F.X l ≤ G.X l) :
    F.Wins z ⊥ := fun y => sub_nonneg.mp ((sub_nonneg.mpr (w y)).trans (price_diff_le h z bot_le))

theorem Wins.top_of_le (w : F.Wins z ⊤) (h : ∀ l, F.X l ≤ G.X l) :
    G.Wins z ⊤ := fun y => sub_nonpos.mp ((price_diff_le h z le_top).trans (sub_nonpos.mpr (w y)))

private def flat (C : Climate) (L : Type*) [CompleteLattice L] (t : ℝ) : Legs C L :=
  ⟨fun _ => Score.constant t, fun _ => Score.bounded_constant t⟩

private theorem flat_par (z : ℝ) (x : L) : (flat C L z).price z x = rk (⊤ : L) := by
  simp only [price, out, μ, flat, mass_constant (C.a_ne _)]
  simp only [Climate.a_none, Climate.a_some,
    Fintype.expect_const]
  rw [← mul_sub, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  simp only [div_eq_inv_mul, mul_neg, neg_mul, neg_add_cancel, add_neg_cancel, Real.exp_zero]
  ring

theorem wins_above (h : ∀ l, F.X l ≤ Score.constant z) :
    F.Wins z ⊥ :=
  Wins.bot_of_le (G := flat C L z) (fun _ => by rw [flat_par, flat_par]) h

theorem wins_below (h : ∀ l, Score.constant z ≤ F.X l) :
    F.Wins z ⊤ :=
  Wins.top_of_le (F := flat C L z) (fun _ => by rw [flat_par, flat_par]) h

structure Mesh (F : Legs C L) (w : ℝ) {n : ℕ} (u : FlagChain L n) (s : Fin (n+1) → ℝ) :
    Prop where
  wins (i) : F.Wins (s i) (u.cut i)
  step (i : Fin n) : s i.succ = s i.castSucc - w

theorem mesh_exists (F : Legs C L) {w : ℝ} (hw : 0 < w) :
    ∃ (n : ℕ) (u : FlagChain L n), ∃ s, F.Mesh w u s := by
  obtain ⟨b, _, h⟩ := range_all F.bounded
  obtain ⟨n, hn⟩ := exists_nat_gt ((2*b+1)/w)
  let s : Fin (n+1) → ℝ := fun i => b + 1 - i.val * w
  choose x hx using fun i => F.exists_wins (s i)
  let u : FlagChain L n := {
    cut := x
    mono := by
      intro i j e
      rcases e.eq_or_lt with rfl | e
      · exact le_rfl
      · apply (hx j).order (hx i)
        unfold s
        gcongr
        exact e
    cut_zero := bot_unique ((wins_above (fun l => (h l).2)).order (hx 0) (by simp [s]))
    cut_last := top_unique ((hx _).order (wins_below (fun l => (h l).1)) (by
      simp only [s, Fin.val_last]
      linarith [(div_lt_iff₀ hw).mp hn])) }
  exact ⟨_, u, s, hx, fun i => by simp [s]; ring⟩

variable {w : ℝ} {n : ℕ} {u : FlagChain L n} {s : Fin (n+1) → ℝ}

theorem Mesh.heat_le (m : F.Mesh w u s) (hw : 0 ≤ w) :
    F.heat ≤ ∑ i : Fin n, Real.exp (s i.castSucc / C.r) *
      (F.μ none (u.hi i) - F.μ none (u.lo i)) := by
  let f (i : Fin n) := C.tent (s i.castSucc)
    (F.μ none (u.hi i) - F.μ none (u.lo i))
    (F.out (u.hi i) - F.out (u.lo i))
  have bound (z : ℝ) : F.low z ≤ ∑ i, f i z := by
    let c := Real.exp (-z / C.θ)
    let g i := if z ≤ s i then F.price z (u.cut i) else F.low z
    have lb (i) : F.low z ≤ g i := by unfold g; split; exact low_le ..; exact le_rfl
    have ub (i) : g i ≤ F.price z (u.cut i) := by unfold g; split; exact le_rfl; exact low_le ..
    let v i := g i + c * F.out (u.cut i)
    have bd (i : Fin n) : v i.succ - v i.castSucc ≤ f i z := by
      unfold v f Climate.tent FlagChain.lo FlagChain.hi
      split_ifs with h
      · have g₁ : g i.castSucc = F.price z (u.cut i.castSucc) := ite_eq_left h
        rw [g₁]
        have g₂ := ub i.succ
        unfold c
        unfold price at g₂ ⊢
        linear_combination g₂
      · have h' : ¬ z ≤ s i.succ := by rw [m.step]; linarith
        simp only [g, ite_eq_right h, ite_eq_right h', c]
        exact le_of_eq (by ring)
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => bd i)
    rw [FlagChain.sum_sub_succ v]
    simp only [v, c, u.cut_zero, u.cut_last, F.out_bot, mul_zero, add_zero]
    have hi := ub 0
    rw [u.cut_zero, F.price_bot] at hi
    linear_combination lb (Fin.last n) + hi
  have int (i : Fin n) : Integrable (f i) := (C.tent_integrates ..).1
  refine (integral_mono F.integrable_low (integrable_finsetSum _ (fun i _ => int i)) bound).trans ?_
  rw [integral_finsetSum _ (fun i _ => int i)]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold f
  rw [(C.tent_integrates ..).2]
  have h := m.wins i.castSucc (u.cut i.succ)
  have := C.θpos
  unfold price at h
  unfold FlagChain.hi FlagChain.lo
  rw [show C.r = 1 - C.θ by linarith [C.θr]] at h ⊢
  linear_combination C.θ * h

end OAI.Optimization.Langlands.Thermal.Legs
