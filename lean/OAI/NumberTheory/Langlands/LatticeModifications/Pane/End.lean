module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Deficit

/-!
# Pane to strip: controlling the terminal gap
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

open Filter Topology

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {M : Λ} {b : Law} {m c x j : ℝ}

namespace Grid

variable (g : Grid) {L : ℝ → ℝ → Λ}

theorem q_ok (hj : b.ok g.j) : b.ok g.q :=
  ⟨g.q_nonneg,g.q_lt.le.trans hj.2⟩

private theorem sum_bound (h : Fence M L m b) (hj : b.ok g.j) :
    ∑ l ∈ Finset.range g.n, g.d*g.T * size M (slit M L (g.k l)) ≤
      m*g.T * (b.area g.q + g.d * b.B g.q) := by
  let f i := m*g.T * (b.area (g.k i) + g.d * b.B (g.k i))
  have hs : ∑ l ∈ Finset.range g.n, (f l - f (l+1)) =
      m*g.T * (b.area g.q + g.d * b.B g.q) := by
    rw [Finset.sum_range_sub' f]
    simp [f,b.zero]
  rw [← hs]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  have ok k (hk : k ≤ g.n) : b.ok (g.k k) :=
    ⟨g.k_nonneg hk, (g.k_le _).trans (g.q_ok hj).2⟩
  have hk := ok i hi.le
  have ha := b.area_lower (ok (i+1) hi) hk (g.k_anti (Nat.lt_succ_self i)).le
  have hd : g.k i - g.k (i+1) = g.d := by unfold k; push_cast; ring
  rw [hd] at ha
  have hr := mul_le_mul_of_nonneg_left (h.bound hk) (mul_nonneg g.d_pos.le g.t_pos.le)
  have hv := mul_le_mul_of_nonneg_left ha (mul_nonneg h.nonneg g.t_pos.le)
  unfold f
  linarith only [hr,hv]

variable [RankCC Λ]

theorem terminal_bound (h : Fence M L m b) (hm : 0 < m)
    (hj : b.ok g.j) (hx : 0 ≤ x) (hjx : g.aperture x ≤ g.j) :
    gap (L (g.aperture x) g.T) (g.P M L g.n x) / m ≤
      loss M L m b (g.aperture x) g.T + x*(b.B g.j - b.B g.q) + g.d*g.T*b.B g.q := by
  have hx' : b.ok (g.aperture x) := ⟨g.ap_nonneg hx, hjx.trans hj.2⟩
  have hb := add_le_add (mul_le_mul_of_nonneg_left (h.bound hj) hx) (g.sum_bound h hj)
  rw [← g.expense h.toReach le_rfl hx] at hb
  have ha := mul_le_mul_of_nonneg_left
    (b.area_lower (g.q_ok hj) hx' (g.ap_ge hx)) (mul_nonneg hm.le g.t_pos.le)
  have he : m*g.T * ((g.aperture x - g.q)*b.B g.q) = m*x * b.B g.q := by
    rw [← mul_assoc,mul_assoc m,mul_comm g.T,sub_mul,g.ap_mul,add_sub_cancel_right]
  rw [he] at ha
  unfold loss cost
  rw [gap_of_le (g.terminal h.toReach hx hjx), gap_of_le (h.le hx'.1 g.t_pos.le),
    div_le_iff₀ hm,add_mul,add_mul,sub_mul,div_mul_cancel₀ _ hm.ne']
  linarith only [ha,hb]

end Grid

/-- Last state of the pane. -/
def Grid.last (g : Grid) (M : Λ) (L : ℝ → ℝ → Λ) : ℝ → Λ :=
  g.P M L g.n

/-- The endpoint strip. -/
def Grid.strip (g : Grid) (L : ℝ → ℝ → Λ) (x : ℝ) :=
  L (g.aperture x) g.T

variable [RankCC Λ]
variable {A : Type*} [GeneralizedBooleanAlgebra A] {μ : A → ℝ}
  {L : A → ℝ → ℝ → Λ} {g : ℕ → Grid}

theorem Zoom.q_ok (hj : b.ok j) (z : Zoom j g) : ∀ᶠ n in atTop, b.ok (g n).q :=
  z.root.mono fun n hn => (g n).q_ok (hn.symm ▸ hj)

theorem View.end_gap (h : View M L μ b)
    (hj : b.ok j) (z : Zoom j g) (Ω : A) (hx : 0 ≤ x) :
    Tendsto (fun i => gap ((g i.1).strip (L i.2) x)
      ((g i.1).last M (L i.2) x) / μ i.2) (scan μ Ω) (𝓝 0) := by
  have ok : ∀ᶠ n in atTop, b.ok ((g n).aperture x) :=
    ((z.ap x).and z.root).mono fun n ⟨ha,hb⟩ =>
      ⟨(g n).ap_nonneg hx, ha.trans (hb.le.trans hj.2)⟩
  have Bq : Tendsto (fun n => b.B (g n).q) atTop (𝓝 (b.B j)) :=
    (b.cont j hj).tendsto.comp (f := fun n => (g n).q)
      (tendsto_nhdsWithin_iff.mpr ⟨z.aim,z.q_ok hj⟩)
  have small : Tendsto (fun n => x*(b.B j - b.B (g n).q) +
      (g n).d*(g n).T*b.B (g n).q) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero,zero_mul,zero_add] using
      ((((tendsto_const_nhds (x:=b.B j)).sub Bq).const_mul x).add (z.mesh.mul Bq))
  have hi := (h.scan_loss Ω z.depth _ ok).add (small.comp (scan_fst μ Ω))
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    ((scan_pos μ Ω).mono fun _ ha => div_nonneg (gap_nonneg ..) ha.le) ?_
  filter_upwards [(scan_fst μ Ω).eventually ((z.ap x).and z.root),scan_pos μ Ω]
    with i ⟨ha,hb⟩ hm
  have hj' : b.ok (g i.1).j := hb.symm ▸ hj
  have hk := (g i.1).terminal_bound (h.fence _) hm hj' hx ha
  rw [hb,add_assoc] at hk
  exact hk

end OAI.NumberTheory.Langlands.LatticeModifications.Pane
