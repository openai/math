module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.End

/-!
# Paying a bounded fee at the root

The pressure fence costs nothing to transport. To transport the
full pressure law one needs to pierce a `Shield` at small
ε > 0 at the top aperture only; this is the step where the peak
generation estimate will enter (the n-chip argument of micro:paid).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

open Filter Topology

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {A : Type*} [GeneralizedBooleanAlgebra A]

/-- Changing endpoint paths by adding a fee bounded by H. -/
structure Toll (M : Λ) (L : A → ℝ → ℝ → Λ) (N : Λ) (R : A → ℝ → ℝ → Λ) (H : ℝ) :
    Prop where
  nonneg : 0 ≤ H
  base : M ≤ N
  lo : shift N (-H) ≤ M
  pay ⦃j t : ℝ⦄ : 0 ≤ j → 0 ≤ t → ∀ a, L a j t ≤ R a j t
  owes ⦃j t : ℝ⦄ : 0 ≤ j → 0 ≤ t → ∀ a, shift (R a j t) (-H) ≤ L a j t

/-- At offset x, only negligible gap beyond the last pane at 0. -/
def Shield (M : Λ) (L : A → ℝ → ℝ → Λ) (μ : A → ℝ) (Ω : A) (g : ℕ → Grid) (x : ℝ) : Prop :=
  Tendsto (fun z => gap ((g z.1).strip (L z.2) x)
    ((g z.1).last M (L z.2) 0) / μ z.2) (scan μ Ω) (𝓝 0)

variable {M N : Λ} {L R : A → ℝ → ℝ → Λ} {μ : A → ℝ}
  {b : Law} {H j x : ℝ} {p : ℕ → Grid}

namespace Toll
variable [RankCC Λ] (e : Toll M L N R H)
include e

omit [GeneralizedBooleanAlgebra A] in
theorem sizes {a : A} (h : Reach M (L a)) (g : Reach N (R a)) (hj : 0 ≤ j) :
    size M (slit M (L a) j) = size N (slit N (R a) j) :=
  le_antisymm ((h.isSlit hj).size_le (g.isSlit hj) fun _ _ =>
      Reach.slit_compare e.lo (fun _ ht => e.owes hj ht a) _)
    ((g.isSlit hj).size_le (h.isSlit hj) (c:=0) fun _ _ =>
      Reach.slit_compare (by simpa using e.base)
        (fun _ ht => by simpa using e.pay hj ht a) _)

theorem fenced (h : Lens M L μ) (g : Fenced N R μ b) : Fenced M L μ b :=
  ⟨h, fun a => ⟨h.reach _,h.nonneg _,fun _ hj =>
    (e.sizes (h.reach a) (g.reach a) hj.1).le.trans ((g.fence a).bound hj)⟩⟩

omit [GeneralizedBooleanAlgebra A] in
theorem equal {a : A} (h : Reach M (L a)) (g : Reach N (R a)) (G : Grid) (hx : 0 ≤ x) :
    rk M - rk (G.last M (L a) x) = rk N - rk (G.last N (R a) x) := by
  rw [Grid.last,Grid.last,G.expense h le_rfl hx,G.expense g le_rfl hx,e.sizes h g G.j_pos.le]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [e.sizes h g (G.k_nonneg (Finset.mem_range.mp hi).le)]

theorem shield (h : Lens M L μ) (g : View N R μ b)
    (Ω : A) (hj : b.ok j) (w : Zoom j p) (hx : H ≤ x) :
    Shield M L μ Ω p x := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (g.end_gap hj w Ω (e.nonneg.trans hx))
    ((scan_pos μ Ω).mono fun _ ha => div_nonneg (gap_nonneg ..) ha.le) ?_
  filter_upwards [scan_pos μ Ω] with z hz
  refine div_le_div_of_nonneg_right ?_ hz.le
  let G := p z.1
  have hd : M ⊓ G.last N (R z.2) x ≤ G.last M (L z.2) 0 := by
    refine (inf_le_inf le_rfl (G.P_anti (g.reach _) le_rfl e.nonneg hx)).trans ?_
    simpa [Grid.last] using G.cross (h.reach z.2) e.nonneg e.lo
      (fun _ hk _ _ ht => e.owes hk ht _) (le_refl 0) le_rfl
  have hp : 0 ≤ G.aperture x := by
    exact G.ap_nonneg (e.nonneg.trans hx)
  apply (gap_anti_right hd _).trans
  refine le_trans ?_ (gap_mono_left (e.pay hp G.t_pos.le _) _)
  rw [Grid.strip,gap,gap,← inf_assoc,inf_eq_left.mpr ((h.reach _).le hp G.t_pos.le)]

private theorem key (a : A) (ha : 0 < μ a)
    (h : Fenced M L μ b) (g : Fenced N R μ b)
    (hj : b.ok j) (G : Grid) (hap : G.aperture x ≤ j) (hx : 0 ≤ x) :
    loss M (L a) (μ a) b G.q G.T ≤
      loss N (R a) (μ a) b G.q G.T +
      gap (L a (G.aperture x) G.T) (G.last M (L a) 0) / μ a + x*b.B j := by
  let p := G.aperture x
  have hp : G.q ≤ p := G.ap_ge hx
  have hjp : p ≤ j := hap
  have hok : b.ok p := ⟨G.ap_nonneg hx,hjp.trans hj.2⟩
  have hdiff : cost M (L a) p G.T - cost M (L a) G.q G.T ≤ μ a * (x * b.B j) := by
    rw [(h.reach _).sec G.q_nonneg hp G.t_pos.le]
    have he : (p-G.q)*G.T = x := by rw [sub_mul,G.ap_mul x]; ring
    rw [he,mul_left_comm]
    exact ((h.fence _).clip_bound hok G.t_pos.le hx).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b.mono hok hj hjp) ha.le) hx)
  have he : cost N (R a) G.q G.T ≤ cost M (L a) p G.T +
      gap (L a (G.aperture x) G.T) (G.last M (L a) 0) := by
    have hf' : G.last N (R a) 0 ≤ R a G.q G.T := by
      have hq : G.aperture 0 ≤ G.j := by simpa [Grid.aperture] using G.q_lt.le
      simpa only [Grid.last, Grid.aperture,zero_div,add_zero] using G.terminal (g.reach a) le_rfl hq
    refine (gap_anti_right hf' N).trans ?_
    have hle : G.last N (R a) 0 ≤ N := G.le (g.reach _) le_rfl le_rfl
    have hle' : G.last M (L a) 0 ≤ M := G.le (h.reach _) le_rfl le_rfl
    rw [gap_of_le hle, ← e.equal (h.reach a) (g.reach a) G le_rfl, ← gap_of_le hle']
    exact gap_triangle ..
  have h' := div_le_div_of_nonneg_right he ha.le
  rw [add_div] at h'
  rw [← div_le_iff₀' ha, sub_div] at hdiff
  unfold loss
  linarith only [hdiff,h']

/-- If the terminal gap can be controlled above the last pane,
at arbitrarily small offsets, full pressure follows. -/
theorem unlock (h : Lens M L μ) (g : View N R μ b)
    (hd : ∀ a, DepthConvex M (L a) b) (w : Zoom b.J p) {c : ℝ} (hc : 0 < c)
    (hs : ∀ Ω x, 0 < x → x < c → Shield M L μ Ω p x) :
    View M L μ b := by
  have hf := e.fenced h g.toFenced
  have hq := w.q_ok b.ok_max
  refine hf.of_remote hd w.depth w.aim hq fun Ω => ?_
  rw [tendsto_order]
  constructor
  · intro r hr
    filter_upwards [scan_pos μ Ω,(scan_fst μ Ω).eventually hq]
      with z hz hq using hr.trans_le ((hf.fence _).loss_nn hz hq (p z.1).t_pos.le)
  intro r hr
  have ht : Tendsto (fun x : ℝ => x*b.B b.J) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id (x:=𝓝 (0:ℝ)))).mul_const (b.B b.J)
  have hex : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < c :=
    Eventually.and self_mem_nhdsWithin
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc))
  obtain ⟨x,⟨hx,hxc⟩,hr⟩ := (hex.and (ht.eventually (gt_mem_nhds hr))).exists
  have hu := ((g.scan_loss Ω w.depth _ hq).add (hs Ω x hx hxc)).add_const (x*b.B b.J)
  rw [add_zero,zero_add] at hu
  have ha : ∀ᶠ n in atTop, (p n).aperture x ≤ b.J :=
    ((w.ap x).and w.root).mono fun _ ⟨a,b⟩ => a.trans b.le
  filter_upwards [scan_pos μ Ω,(scan_fst μ Ω).eventually ha,hu.eventually (gt_mem_nhds hr)]
    with z hz ht hu using (e.key _ hz hf g.toFenced b.ok_max _ ht hx.le).trans_lt hu

end Toll
end OAI.NumberTheory.Langlands.LatticeModifications.Pane
