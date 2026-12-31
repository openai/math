module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Slit

/-!
# Finite reweighting grid

A Grid fixes root aperture j and steps down apertures q,q−d,...
(as geometry asks for deformations). At each step, modify the pane
by restricting a weaker aperture a little more.

Arithmetic here explicit so that the estimates work pointwise on
each mask and can be summed over any partition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

/-- Pane design, at aperture j and depth T. We will choose q=j−C/T
a bit lower, to compare a width-b pane (b≤C) to an endpoint strip
starting at q. -/
structure Grid where
  T : ℝ
  j : ℝ
  q : ℝ
  n : ℕ
  d : ℝ
  t_pos : 0 < T
  d_pos : 0 < d
  q_eq : q = n*d
  q_lt : q < j

namespace Grid

variable (g : Grid)

/-- Aperture of the step out of state i. -/
def k (i : ℕ) : ℝ := g.q - i*g.d

/-- Stepped depth accumulated in state i. -/
def s (i : ℕ) : ℝ := i*g.d*g.T

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]

/-- State-i pane. From strongest aperture down, add
requirements at weaker cuts, paying more for each. -/
def P (M : Λ) (L : ℝ → ℝ → Λ) : ℕ → ℝ → Λ
  | 0, x => slit M L g.j x
  | i+1, x => P M L i x ⊓ slit M L (g.k i) (x + g.s (i+1))

variable {i : ℕ}

@[simp] theorem k_zero : g.k 0 = g.q := by simp [k]
@[simp] theorem s_zero : g.s 0 = 0 := by simp [s]
@[simp] theorem k_n : g.k g.n = 0 := by simp [k,g.q_eq]
@[simp] theorem s_n : g.s g.n = g.q*g.T := by rw [s,g.q_eq]

theorem k_anti : StrictAnti g.k :=
  fun _ _ h => sub_lt_sub_left (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) g.d_pos) _

theorem s_mono : Monotone g.s :=
  fun _ _ h => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) g.d_pos.le) g.t_pos.le

theorem k_nonneg (hi : i ≤ g.n) : 0 ≤ g.k i := by
  simpa using g.k_anti.antitone hi

theorem k_pos (hi : i < g.n) : 0 < g.k i := by simpa using g.k_anti hi

theorem q_nonneg : 0 ≤ g.q := by simpa using g.k_nonneg (Nat.zero_le _)

theorem j_pos : 0 < g.j := g.q_nonneg.trans_lt g.q_lt

theorem k_le (i : ℕ) : g.k i ≤ g.q := by simpa using g.k_anti.antitone (Nat.zero_le i)

theorem s_nonneg (i : ℕ) : 0 ≤ g.s i := by simpa using g.s_mono (Nat.zero_le i)

theorem s_succ (i : ℕ) : g.s (i+1) = g.s i + g.d*g.T := by
  unfold s; push_cast; ring

variable [RankCC Λ] {M : Λ} {L : ℝ → ℝ → Λ} (h : Reach M L)
variable {x y : ℝ}
include h

theorem P_anti (hi : i ≤ g.n) (hx : 0 ≤ x) (hxy : x ≤ y) :
    g.P M L i y ≤ g.P M L i x := by
  induction i with
  | zero => rw [P,P]; exact (h.isSlit g.j_pos.le).anti hx hxy
  | succ i ih =>
    have hi' : i ≤ g.n := Nat.le_of_succ_le hi
    rw [P,P]
    exact inf_le_inf (ih hi') ((h.isSlit (g.k_nonneg hi')).anti
      (add_nonneg hx (g.s_nonneg _)) (by gcongr))

theorem lower (hi : i ≤ g.n) (hx : 0 ≤ x) :
    shift M (-(x+g.s i)) ≤ g.P M L i x := by
  induction i with
  | zero =>
    rw [P,s_zero,add_zero]
    exact (h.isSlit g.j_pos.le).lower hx
  | succ i ih =>
    rw [P]
    have hi' := Nat.le_of_succ_le hi
    refine le_inf ((shift_mono le_rfl ?_).trans (ih hi'))
      ((h.isSlit (g.k_nonneg hi')).lower (add_nonneg hx (g.s_nonneg _)))
    exact neg_le_neg (by gcongr; exact g.s_mono (by omega))

theorem upper (hi : i ≤ g.n) (x : ℝ) :
    g.P M L i x ≤ slit M L (g.k i) (x+g.s i) := by
  cases i with
  | zero =>
    rw [P,s_zero,add_zero,k_zero]
    exact h.slit_anti g.q_nonneg g.q_lt.le _
  | succ i =>
    rw [P]
    exact inf_le_right.trans
      (h.slit_anti (g.k_nonneg hi) (g.k_anti (Nat.lt_succ_self i)).le _)

theorem le (hi : i ≤ g.n) (hx : 0 ≤ x) : g.P M L i x ≤ M :=
  (g.upper h hi x).trans ((h.isSlit (g.k_nonneg hi)).le (add_nonneg hx (g.s_nonneg _)))

theorem cover (hi : i ≤ g.n) (hx : 0 ≤ x) (hy : x + g.s i ≤ y) :
    g.P M L i x ⊔ slit M L (g.k i) y = slit M L (g.k i) (x + g.s i) := by
  have hs := h.isSlit (g.k_nonneg hi)
  have hx' := add_nonneg hx (g.s_nonneg i)
  refine le_antisymm (sup_le (g.upper h hi x) (hs.anti hx' hy)) ?_
  rw [← hs.short hx' hy,sup_comm]
  exact sup_le_sup (g.lower h hi hx) le_rfl

omit h in
theorem step_le (i : ℕ) (x : ℝ) : x + g.s i ≤ x + g.s (i+1) := by
  gcongr; exact g.s_mono (by omega)

theorem increment (hi : i < g.n) (hx : 0 ≤ x) :
    rk (g.P M L i x) - rk (g.P M L (i+1) x) =
      g.d*g.T * size M (slit M L (g.k i)) := by
  rw [P.eq_2]
  have hs := h.isSlit (g.k_nonneg hi.le)
  have hr (j) := hs.linear (add_nonneg hx (g.s_nonneg j))
  simp only [gap_of_le (hs.le (add_nonneg hx (g.s_nonneg _)))] at hr
  have hm := rk_sup_add_rk_inf (g.P M L i x) (slit M L (g.k i) (x + g.s (i+1)))
  rw [g.cover h hi.le hx (g.step_le i x)] at hm
  have hv : (x + g.s (i+1)) * size M (slit M L (g.k i)) =
      (x + g.s i) * size M (slit M L (g.k i)) +
        g.d*g.T * size M (slit M L (g.k i)) := by rw [s_succ]; ring
  linarith [hr i,hr (i+1)]

theorem expense (hi : i ≤ g.n) (hx : 0 ≤ x) :
    rk M - rk (g.P M L i x) = x * size M (slit M L g.j) +
      ∑ l ∈ Finset.range i, g.d*g.T * size M (slit M L (g.k l)) := by
  induction i with
  | zero =>
    rw [← (h.isSlit g.j_pos.le).linear hx, P, Finset.range_zero, Finset.sum_empty, add_zero,
      gap_of_le ((h.isSlit g.j_pos.le).le hx)]
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih (by omega), ← g.increment h hi hx]
    ring

omit h [RankCC Λ] in
private theorem slice {K : ℝ → Λ} (hs : Slit M K) {u v W : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ W) :
    shift M (-u) ⊓ K v ≤ shift (K W) (-u) ⊔ shift M (-v) := by
  have hl := hs.delay (sub_nonneg.mpr hv) hu
  rw [sub_add_cancel] at hl
  rw [inf_comm, hl, ← hs.short (sub_nonneg.mpr hv) ((sub_le_self v hu).trans hw),
    shift_sup, shift_shift, show -(v-u)+ -u = -v by ring]

/-- Terminal strip aperture. -/
def aperture (x : ℝ) := g.q + x/g.T

omit h in
theorem ap_mul (x : ℝ) : g.aperture x * g.T = x + g.q*g.T := by
  rw [aperture,add_mul,div_mul_cancel₀ _ g.t_pos.ne',add_comm]

omit h in
theorem ap_ge (hx : 0 ≤ x) : g.q ≤ g.aperture x :=
  le_add_of_nonneg_right (div_nonneg hx g.t_pos.le)

omit h in
theorem ap_nonneg (hx : 0 ≤ x) : 0 ≤ g.aperture x :=
  g.q_nonneg.trans (g.ap_ge hx)

/-- Pane to endpoint inclusion by decomposing into pieces in deeper slits. -/
theorem terminal (hx : 0 ≤ x) (hy : g.aperture x ≤ g.j) :
    g.P M L g.n x ≤ L (g.aperture x) g.T := by
  let W := g.j*g.T
  have hW : x+g.q*g.T ≤ W := (g.ap_mul x).ge.trans (by unfold W; gcongr; exact g.t_pos.le)
  have aux (i) (hi : i ≤ g.n) :
      g.P M L i x ≤ (L (g.aperture x) g.T ⊓ slit M L (g.k i) W)
        ⊔ shift M (-(x + g.s i)) := by
    induction i with
    | zero =>
      rw [P,s_zero,add_zero,k_zero]
      have hx' : x ≤ W := (le_add_of_nonneg_right (mul_nonneg g.q_nonneg g.t_pos.le)).trans hW
      rw [← (h.isSlit g.j_pos.le).short hx hx']
      exact sup_le_sup (le_inf
        ((h.slit_end g.j_pos.le g.t_pos.le le_rfl).trans (h.anti (g.ap_nonneg hx) hy g.t_pos.le))
        (h.slit_anti g.q_nonneg g.q_lt.le _)) le_rfl
    | succ i ih =>
      rw [P]
      have hi' := Nat.le_of_succ_le hi
      have u := add_nonneg hx (g.s_nonneg i)
      have v := g.step_le i x
      have w : x + g.s (i+1) ≤ W :=
        (add_le_add le_rfl ((g.s_mono hi).trans g.s_n.le)).trans hW
      have hk := g.k_nonneg hi'
      have hs := h.isSlit hk
      have weaker := h.slit_anti (g.k_nonneg hi) (g.k_anti (Nat.lt_succ_self i)).le W
      refine (inf_le_inf_right _ (ih hi')).trans ?_
      rw [sup_inf_assoc_of_le _ (inf_le_right.trans (hs.anti (u.trans v) w))]
      refine sup_le ((inf_le_inf le_rfl weaker).trans le_sup_left)
        ((slice hs u v w).trans (sup_le_sup (le_inf ?_ ?_) le_rfl))
      · have pay : (g.aperture x - g.k i)*g.T = x+g.s i := by
          rw [sub_mul,g.ap_mul,k,s]
          ring
        have hkW : g.k i*g.T ≤ W :=
          mul_le_mul_of_nonneg_right ((g.k_le i).trans g.q_lt.le) g.t_pos.le
        refine (shift_mono (h.slit_end hk g.t_pos.le hkW) le_rfl).trans ?_
        rw [← pay]
        exact h.move_clip hk ((g.k_le i).trans (g.ap_ge hx)) g.t_pos.le
      · refine le_trans ?_ weaker
        simpa using shift_mono (le_refl (slit M L (g.k i) W)) (neg_nonpos.mpr u)
  refine (aux _ le_rfl).trans (sup_le inf_le_left ?_)
  rw [s_n, ← g.ap_mul]
  exact h.lower (g.ap_nonneg hx) g.t_pos.le

/-- If N is M with fee waived, deeper shifted pane entails the pane. -/
theorem cross {N : Λ} {R : ℝ → ℝ → Λ} {c : ℝ} (hc : 0 ≤ c)
    (hm : shift N (-c) ≤ M) (hl : ∀ k, 0 ≤ k → k ≤ g.j → ∀ t, 0 ≤ t →
      shift (R k t) (-c) ≤ L k t) (hx : 0 ≤ x) (hi : i ≤ g.n) :
    M ⊓ g.P N R i (x+c) ≤ g.P M L i x := by
  induction i with
  | zero =>
    rw [P,P]
    exact (h.isSlit g.j_pos.le).cross hx hc (Reach.slit_compare hm (hl _ g.j_pos.le le_rfl) _)
  | succ i ih =>
    rw [P,P,add_right_comm x c]
    have hi' := Nat.le_of_succ_le hi
    have hk := g.k_nonneg hi'
    exact le_inf ((inf_le_inf le_rfl inf_le_left).trans (ih hi'))
      ((inf_le_inf le_rfl inf_le_right).trans ((h.isSlit hk).cross
        (add_nonneg hx (g.s_nonneg _)) hc
        (Reach.slit_compare hm (hl _ hk ((g.k_le _).trans g.q_lt.le)) _)))

end Grid
end OAI.NumberTheory.Langlands.LatticeModifications.Pane
