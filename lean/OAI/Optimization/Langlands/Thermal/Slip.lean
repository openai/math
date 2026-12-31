module

public import OAI.Optimization.Langlands.Thermal.Ladder

/-!
# Soft uncrossing for nearby predictors
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}
variable {P : Probe C} {W : Lens C} {c d : ℝ} {T T' : Score P.L}

/-- Upper bound on integral, not requiring measurability. -/
def Costs (f : ℝ → ℝ) (x : ℝ) : Prop := ∃ g y, Pays g y ∧ (∀ z, f z ≤ g z) ∧ y ≤ x

namespace Costs

variable {f g : ℝ → ℝ} {x y : ℝ}

theorem paid (h : Pays f x) : Costs f x := ⟨f, x, h, fun _ => le_rfl, le_rfl⟩

theorem mono (h : Costs g x) (e : ∀ z, f z ≤ g z) : Costs f x := by
  obtain ⟨u, t, k, l, b⟩ := h
  exact ⟨u, t, k, fun z => (e z).trans (l z), b⟩

theorem relax (h : Costs g x) (e : x ≤ y) : Costs g y := by
  obtain ⟨u, t, k, l, b⟩ := h
  exact ⟨u, t, k, l, b.trans e⟩

theorem add (hf : Costs f x) (hg : Costs g y) : Costs (fun z => f z + g z) (x+y) := by
  obtain ⟨_, _, i, h, k⟩ := hf
  obtain ⟨_, _, j, l, m⟩ := hg
  exact ⟨_, _, i.add j, fun z => add_le_add (h z) (l z), add_le_add k m⟩

theorem mul (hf : Costs f x) {a : ℝ} (ha : 0 ≤ a) : Costs (fun z => a * f z) (a*x) := by
  obtain ⟨_, _, i, h, k⟩ := hf
  exact ⟨_, _, i.mul a, fun z => mul_le_mul_of_nonneg_left (h z) ha, mul_le_mul_of_nonneg_left k ha⟩

theorem box {s : Set ℝ} (h : Costs f x) (n : ∀ z, 0 ≤ f z) (ig : IntegrableOn g s)
    (e : ∀ z, g z ≤ f z) :
    (∫ z in s, g z) ≤ x := by
  obtain ⟨u, t, k, l, b⟩ := h
  apply (integral_mono ig k.1.integrableOn (fun z => (e z).trans (l z))).trans
  exact (setIntegral_le_integral k.1 (.of_forall fun z => (n z).trans (l z))).trans
    (k.2.trans_le b)

end Costs

namespace Mint

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {F G : Score L}

private theorem fork (h : Mint F) (k : Mint G) (z t : ℝ) (a : 0 ≤ 1+t) (b : 0 ≤ 1-t) :
    t*z * rdist (F.ge z) (G.ge z) ≤
      cash F ((1+t)*z) + cash F ((1-t)*z)
        - (cash F z + cash G z)
        + (G.pair (.ind (G.ge z)) - F.pair (.ind (G.ge z))) := by
  have m := h.l2.l1
  let x := F.ge z
  let y := G.ge z
  have i := Score.pair_ind_sub_le_call m (x ⊓ y) ((1+t)*z)
  have j := Score.pair_ind_sub_le_call m (x ⊔ y) ((1-t)*z)
  have nz (u : ℝ) (hu : 0 ≤ u) : min (u*z) 0 = u * min z 0 := by
    rw [mul_min_of_nonneg _ _ hu, mul_zero]
  unfold cash
  rw [rdist_eq, nz _ a, nz _ b]
  have s := Score.supermodular_pair_ind m x y
  linarith [Score.pair_ind_ge m z, Score.pair_ind_ge k.l2.l1 z,
    congrArg (z * ·) (rk_sup_add_rk_inf x y)]

private theorem drift_scaled (h : Mint F) (k : Mint G) {t : ℝ} (ht : 0 ≤ t) (half : t ≤ 1/2) :
    Costs (fun z => t * |z| * rdist (F.ge z) (G.ge z))
      (F.d2 G^2 / 2 + (t^2/((1+t)*(1-t))) * F.pair F) := by
  have a : 0 < 1+t := by linarith
  have b : 0 < 1-t := by linarith
  refine ⟨_, _, (((h.pays.comp a.ne').add (h.pays.comp b.ne')).sub
    (h.pays.add k.pays)).add ((k.layer k).sub (h.layer k)), ?_, ?_⟩
  · intro z
    dsimp only
    rcases le_total 0 z with p|p
    · rw [abs_of_nonneg p]
      exact h.fork k z t a.le b.le
    · have l := h.fork k z (-t) (by linarith) (by linarith)
      rw [abs_of_nonpos p, mul_neg, ← neg_mul]
      simpa [sub_eq_add_neg, add_comm] using l
  · rw [Score.d2_sq h.l2 k.l2, abs_of_pos a, abs_of_pos b]
    apply le_of_eq
    field_simp
    ring

theorem drift (h : Mint F) (k : Mint G) {t : ℝ} (ht : 0 < t) (half : t ≤ 1/2)
    (small : F.d2 G ≤ t) :
    Costs (fun z => |z| * rdist (F.ge z) (G.ge z)) (t + 2 * t * F.pair F) := by
  have i := (h.drift_scaled k ht.le half).mul (inv_pos.mpr ht).le
  apply (i.mono (fun z => ?_)).relax
  · rw [inv_mul_le_iff₀ ht, mul_add, ← mul_assoc t (2*t)]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (Score.pair_self_nonneg _))
    · linarith [pow_le_pow_left₀ (F.d2_nonneg G) small 2, sq_nonneg t]
    · have l : 1/2 ≤ (1+t)*(1-t) := by
        linarith [pow_le_pow_left₀ ht.le half 2]
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left l (sq_nonneg t)]
  · rw [mul_assoc t, inv_mul_cancel_left₀ ht.ne']

end Mint

namespace Pulse

open Probability.Langlands

variable (s : Pulse P W)

theorem swing (hc : 0 < c) (B : Tail P) (x y : W.K) (t : ℝ) (ht : 0 ≤ t) :
    s.blue c B.B y - s.blue c B.B x ≤
      t * rdist x y + (B.pile W t + B.pile W (-t)) := by
  let o := x ⊓ y
  have e : rdist x y = (rk x - rk o) + (rk y - rk o) := by
    simp [rdist, gap, o, inf_comm]
  rw [e, ← W.balance x, ← W.balance y, ← W.balance o]
  unfold blue Tail.pile
  rw [W.av, W.av, ← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib,
    ← Finset.expect_sub_distrib, ← Finset.expect_add_distrib,
    ← Finset.expect_add_distrib, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply av_mono
  intro i
  have u := s.inc_upper hc (some i) (B.bounded i) (show o ≤ y from inf_le_right) t
  have l := s.inc_lower hc (some i) (B.bounded i) (show o ≤ x from inf_le_left) (-t)
  rw [B.mean] at l
  rw [Lens.M, cash, cash, min_eq_right ht, min_eq_left (neg_nonpos.mpr ht)]
  linarith

def endCut (z : ℝ) := (s.pick C.last).ge z

def startCut (z : ℝ) := (s.pick 1).ge z

def drag (z : ℝ) :=
  (2 * C.p^14) * (|z| * rdist (s.endCut z) (s.startCut z)) +
    (P.tail.inwards.pile W (C.p^14*z) + P.tail.inwards.pile W (-C.p^14*z))

theorem drag_nn (z) : 0 ≤ s.drag z := by
  apply add_nonneg _ (add_nonneg (Tail.nn ..) (Tail.nn ..))
  exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg z) (rdist_nonneg ..))

theorem rough (z) :
    callPayoff (s.pick 1).law z ≤
      s.blue 1 P.tail.inwards.B (s.endCut z) - z * rk (s.endCut z) + s.drag z := by
  let x := s.endCut z
  let y := s.startCut z
  have e : callPayoff (s.pick 1).law z ≤ s.blue 1 P.tail.inwards.B y - z * rk y :=
    (le_add_of_nonneg_left (s.slack_nn zero_lt_one (P.bounded none)
      (s.affordable zero_lt_one P.tail.legs z))).trans (s.read_cost zero_lt_one P.tail z)
  have hD : 1 ≤ C.p^14 := one_le_pow₀ C.one
  have a := s.swing zero_lt_one P.tail.inwards x y (C.p^14 * |z|) (by positivity)
  have l : z * (rk x - rk y) ≤ (C.p^14 * |z|) * rdist x y := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (le_mul_of_one_le_left (abs_nonneg _) hD)
      (abs_rk_sub_le_rdist x y) (abs_nonneg _) (by positivity)
  have swap (f : ℝ → ℝ) (d : ℝ) :
      f (d*z) + f (-d*z) = f (d * |z|) + f (-(d*|z|)) := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h, neg_mul]
    · rw [abs_of_nonpos h, mul_neg, neg_neg, neg_mul, add_comm]
  rw [drag, swap]
  linarith

theorem drag_cost (g : s.Good) : Costs s.drag (2*C.η 12) := by
  have r := s.pick_mint C.last_pos
  have h := r.drift (s.pick_mint zero_lt_one) (C.ηpos 32)
    (one_div_le_one_div_of_le
      (by norm_num) ((by norm_num : (2:ℝ) ≤ 10).trans (C.ten_pow (by decide)))) (s.span g)
  have b : (s.pick C.last).pair (s.pick C.last) ≤ C.p^2 :=
    (s.energy C.last_pos P.tail).trans (W.fade_bound P)
  have k : Costs (fun z => |z| * rdist (s.endCut z) (s.startCut z)) (3*C.η 30) := by
    apply h.relax
    linarith [C.down 2 32 30, C.low 30 32, C.ηpos 32,
      mul_le_mul_of_nonneg_left b (C.ηpos 32).le]
  have p := P.tail.inwards.pays W
  have d := pow_pos C.ppos 14
  apply ((k.mul (by positivity : 0 ≤ 2*C.p^14)).add
    (Costs.paid ((p.comp d.ne').add (p.comp (neg_ne_zero.mpr d.ne'))))).relax
  rw [abs_neg, abs_of_pos d, ← add_div, add_halves]
  have e : P.tail.inwards.energy W / C.p^14 ≤ C.η 12 := by
    rw [div_eq_mul_one_div, ← C.down 2 14 12]
    exact mul_le_mul_of_nonneg_right (W.fade_bound P) (C.ηpos 14).le
  linarith [C.down 14 30 16, C.low 12 16, C.ηpos 16]

end Pulse
end OAI.Optimization.Langlands.Thermal

