module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Fence

/-!
# Removing a pressure deficit

If pressure increments in depth are nondecreasing, the deficit
is nondecreasing in depth too, since concave, nonnegative, and on
a whole half-line. Thus enough to check at apertures approaching
the endpoint and large depths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

open Filter Topology

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {M : Λ} {b : Law} {i j s t m : ℝ}

/-- Deficit per area at depth t (used only at positive m). -/
def loss (M : Λ) (L : ℝ → ℝ → Λ) (m : ℝ) (b : Law) (j t : ℝ) :=
  t * b.area j - cost M L j t / m

/-- Convexity in depth of pressure. -/
def DepthConvex (M : Λ) (L : ℝ → ℝ → Λ) (b : Law) :=
  ∀ ⦃j s d : ℝ⦄, b.ok j → 0 ≤ s → 0 ≤ d →
    cost M L j (s+d) - cost M L j s ≤ cost M L j (s+d+d) - cost M L j (s+d)

namespace Fence
variable [RankCC Λ] {L : ℝ → ℝ → Λ} (h : Fence M L m b)
include h

theorem loss_nn (hm : 0 < m) (hj : b.ok j) (ht : 0 ≤ t) :
    0 ≤ loss M L m b j t :=
  sub_nonneg.mpr ((div_le_iff₀' hm).mpr (h.budget hj ht))

theorem loss_mono (hm : 0 < m) (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j) (ht : 0 ≤ t) :
    loss M L m b i t ≤ loss M L m b j t := by
  unfold loss
  have hk := h.curve hi hj hij ht
  rw [mul_assoc, ← div_le_iff₀' hm, sub_div] at hk
  linarith

omit h in
private theorem half_line (f : ℝ → ℝ) (nn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (step : ∀ s d, 0 ≤ s → 0 ≤ d → f (s+d+d) - f (s+d) ≤ f (s+d) - f s)
    (hs : 0 ≤ s) (hst : s ≤ t) : f s ≤ f t := by
  by_contra! he
  obtain ⟨n,hn⟩ := exists_lt_nsmul (sub_pos.mpr he) (f s)
  let d := t-s
  have hd := sub_nonneg.mpr hst
  have hs' (k : ℕ) : 0 ≤ s + k*d := by unfold d; positivity
  have drop (k : ℕ) : f (s+k*d+d) - f (s+k*d) ≤ f t - f s := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      push_cast
      rw [add_mul, one_mul, ← add_assoc]
      exact (step _ _ (hs' k) hd).trans ih
  have bd (k : ℕ) : k*(f s - f t) ≤ f s - f (s+k*d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [add_mul _ _ d,one_mul,← add_assoc]
      linarith only [ih,drop k]
  rw [nsmul_eq_mul] at hn
  exact hn.not_ge ((bd n).trans (sub_le_self _ (nn _ (hs' n))))

theorem loss_depth (hc : DepthConvex M L b)
    (hm : 0 < m) (hj : b.ok j) (hs : 0 ≤ s) (hst : s ≤ t) :
    loss M L m b j s ≤ loss M L m b j t := by
  refine half_line _ (fun _ => h.loss_nn hm hj) ?_ hs hst
  intro x d hx hd
  unfold loss
  have hi := div_le_div_of_nonneg_right (hc hj hx hd) hm.le
  rw [sub_div,sub_div] at hi
  linarith only [hi]

theorem loss_bound (hc : DepthConvex M L b)
    (hm : 0 < m) (hi : b.ok i) (hj : b.ok j) (hs : 0 ≤ s) (hst : s ≤ t) :
    loss M L m b i s ≤ loss M L m b j t + s * ((b.J-j)*b.B b.J) := by
  apply (h.loss_mono hm hi b.ok_max hi.2 hs).trans
  refine le_trans ?_ (add_le_add (h.loss_depth hc hm hj hs hst) le_rfl)
  have ha := mul_le_mul_of_nonneg_left (b.area_upper hj b.ok_max hj.2) hs
  have hcost : cost M L j s ≤ cost M L b.J s :=
    gap_anti_right (h.anti hj.1 hj.2 hs) M
  unfold loss
  linarith [div_le_div_of_nonneg_right hcost hm.le]

end Fence

variable {A : Type*} [GeneralizedBooleanAlgebra A] {μ : A → ℝ}
  {L : A → ℝ → ℝ → Λ}

/-- Convergence of an a-only quantity on all scans. -/
theorem lit_of_scans {f : A → ℝ} {p : Filter ℝ}
    (h : ∀ Ω : A, Tendsto (fun z => f z.2) (scan μ Ω) p) :
    Tendsto f (Mask.lit μ) p := by
  intro s hs
  apply Mask.eventually_lit.mpr
  apply Mask.eventually_tiny.mpr
  intro Ω
  have he := (scan_iff μ Ω).mp ((h Ω).eventually (show ∀ᶠ x in p, x ∈ s from hs))
  exact Mask.eventually_lit.mp he.exists.choose_spec

theorem Fenced.of_remote [RankCC Λ] (h : Fenced M L μ b)
    (hc : ∀ a, DepthConvex M (L a) b)
    {T q : ℕ → ℝ} (hd : Tendsto T atTop atTop)
    (hq : Tendsto q atTop (𝓝 b.J)) (hq' : ∀ᶠ T in atTop, b.ok (q T))
    (hh : ∀ Ω, Tendsto (fun z => loss M (L z.2) (μ z.2) b (q z.1) (T z.1))
      (scan μ Ω) (𝓝 0)) :
    View M L μ b := by
  refine ⟨h,?_⟩
  intro i t hi ht
  refine lit_of_scans fun Ω => ?_
  have hfst := scan_fst μ Ω
  have hfee : Tendsto (fun z => t * ((b.J - q z.1)*b.B b.J)) (scan μ Ω) (𝓝 0) := by
    simpa [Function.comp_def] using
      (((tendsto_const_nhds (x:=b.J)).sub (hq.comp hfst)).mul_const (b.B b.J)).const_mul t
  have he := (hh Ω).add hfee
  rw [add_zero] at he
  have hd : Tendsto (fun z => loss M (L z.2) (μ z.2) b i t) (scan μ Ω) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      ((scan_pos μ Ω).mono fun z hz => (h.fence _).loss_nn hz hi ht) ?_
    filter_upwards [scan_pos μ Ω,hfst.eventually hq',(hd.comp hfst).eventually (eventually_ge_atTop t)]
      with z hz hqz htz using (h.fence z.2).loss_bound (hc _) hz hi hqz ht htz
  simpa [loss] using (tendsto_const_nhds (x:= t*b.area i)).sub hd

theorem View.scan_loss (h : View M L μ b)
    (Ω : A) {T : ℕ → ℝ} (hd : Tendsto T atTop atTop)
    (q : ℕ → ℝ) (hq : ∀ᶠ T in atTop, b.ok (q T)) :
    Tendsto (fun z => loss M (L z.2) (μ z.2) b (q z.1) (T z.1)) (scan μ Ω) (𝓝 0) := by
  intro s hs
  apply (scan_iff μ Ω).mpr
  filter_upwards [hq,hd.eventually (eventually_ge_atTop 0)] with i hq ht
  have hd : Tendsto (fun a => loss M (L a) (μ a) b (q i) (T i)) (Mask.lit μ) (𝓝 0) := by
    simpa [loss] using (tendsto_const_nhds (x:=T i*b.area (q i))).sub (h.attain hq ht)
  exact hd.mono_left (Mask.lit_mono μ (Mask.bits_le Ω)) hs

end OAI.NumberTheory.Langlands.LatticeModifications.Pane
