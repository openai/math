module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Differentiating limits of discrete evolutions

A lemma used to prove the matrix-volume spreading formula through a
transport PDE. Each index coordinate runs from 0 to N(j); we only take a
limit function at the diagonal time t (all index ratios near t). To compute
its derivative, differentiate counts in each coordinate, and sum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Discrete

open Set Filter Topology

variable {X κ S : Type} [NormedAddCommGroup X] [Fintype κ]

def ratio (N p : κ → ℕ) (j : κ) := (p j : ℝ) / N j

open Classical in
def tick (p : κ → ℕ) (j : κ) : κ → ℕ := p + Pi.single j 1

def difference (f : (κ → ℕ) → ℝ) (N p : κ → ℕ) (j : κ) :=
  N j * (f (tick p j) - f p)

def clip (t : ℝ) := max 0 (min t 1)

def floor (N : κ → ℕ) (t : ℝ) (j : κ) := ⌊clip t * N j⌋₊

variable {u : Ultrafilter S} {N : S → κ → ℕ} {f : S → X → (κ → ℕ) → ℝ}

/-- Counts approximating diagonal time t. -/
structure Approx (l : Filter S) (N : S → κ → ℕ) (p : S → κ → ℕ) (t : ℝ) : Prop where
  le : ∀ᶠ s in l, p s ≤ N s
  lim (j) : Tendsto (fun s => ratio (N s) (p s) j) l (𝓝 t)

/-- Bounds required for convergence of the discrete evolution. -/
structure Evolution (l : Filter S) (N : S → κ → ℕ)
    (f : S → X → (κ → ℕ) → ℝ) : Prop where
  big (j) : Tendsto (fun s => N s j) l atTop
  bound (x) : ∃ C : ℝ, ∀ᶠ s in l, ∀ p ≤ N s, ‖f s x p‖ ≤ C
  lip (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in l, ∀ p ≤ N s, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
    dist (f s x p) (f s y p) ≤ C * dist x y
  diff (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in l, ∀ x, ‖x‖ ≤ r → ∀ p ≤ N s, ∀ j,
    |difference (f s x) (N s) p j| ≤ C

def limit (u : Ultrafilter S) (N : S → κ → ℕ) (f : S → X → (κ → ℕ) → ℝ)
    (z : X × ℝ) : ℝ :=
  limUnder u fun s => f s z.1 (floor (N s) z.2)

section

variable {n p q : κ → ℕ} {t t' : ℝ}

omit [Fintype κ] in
lemma tick_apply [DecidableEq κ] (j i : κ) :
    tick p j i = p i + if i = j then 1 else 0 := by
  simp [tick, Pi.single_apply]

private lemma finite (n : κ → ℕ) : (Iic n).Finite :=
  Set.Finite.pi' (fun j => finite_Iic (n j))

private lemma lift_pred (hpq : p ≤ q) (P : (κ → ℕ) → Prop) (init : P p)
    (step : ∀ k ∈ Icc p q, P k → ∀ j, P (tick k j)) : P q := by
  classical
  have h : {k | k ∈ Icc p q ∧ P k}.Finite :=
    (finite q).subset (fun k hk => hk.1.2)
  obtain ⟨k,⟨hk,ih⟩,hm⟩ := h.exists_maximal ⟨p, ⟨le_rfl,hpq⟩, init⟩
  suffices q ≤ k by rwa [this.antisymm hk.2]
  intro j
  by_contra! hj
  have h1 : k ≤ tick k j := fun i => by rw [tick_apply]; exact Nat.le_add_right ..
  have h2 : tick k j ≤ q := by
    intro i
    rw [tick_apply]
    split
    · subst i; exact hj
    · simpa using hk.2 i
  simpa [tick_apply] using hm ⟨⟨hk.1.trans h1,h2⟩, step k hk ih j⟩ h1 j

private lemma sum_bounds (hn : ∀ j, 0 < n j) (hpq : p ≤ q)
    (g : (κ → ℕ) → ℝ) (c : κ → ℝ) {C : ℝ}
    (h : ∀ k ∈ Icc p q, ∀ j, |difference g n k j - c j| ≤ C) :
    |g q - g p - ∑ j, c j * (ratio n q j - ratio n p j)| ≤
      ∑ j, C * (ratio n q j - ratio n p j) := by
  classical
  refine lift_pred hpq (fun r => |g r - g p - ∑ j, c j * (ratio n r j - ratio n p j)| ≤
    ∑ j, C * (ratio n r j - ratio n p j)) (by simp) ?_
  intro k hk ih j
  have hj : 0 < (n j : ℝ) := by exact_mod_cast hn j
  have hstep : |g (tick k j) - g k - c j / n j| ≤ C / n j := by
    rw [le_div_iff₀' hj, ← abs_of_pos hj, ← abs_mul]
    simp only [abs_of_pos hj]
    rw [mul_sub, mul_div_cancel₀ _ hj.ne']
    exact h k hk j
  have sum (d : κ → ℝ) :
      ∑ i, d i * (ratio n (tick k j) i - ratio n p i) =
        (∑ i, d i * (ratio n k i - ratio n p i)) + d j / n j := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [ratio, tick_apply]; ring
    · intro i _ hij; simp [ratio, tick_apply, hij]
    · simp
  rw [sum, sum (fun _ => C)]
  rw [abs_le] at *
  constructor <;> linarith

omit [Fintype κ] in
private lemma ratio_inf (j : κ) :
    ratio n (p ⊓ q) j = min (ratio n p j) (ratio n q j) :=
  ((show Monotone (fun a : ℕ => (a : ℝ) / n j) from fun a b h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)).map_min)

private lemma dist_bound (hn : ∀ j, 0 < n j) (hp : p ≤ n) (hq : q ≤ n)
    (g : (κ → ℕ) → ℝ) {C : ℝ} (h : ∀ k ≤ n, ∀ j, |difference g n k j| ≤ C) :
    dist (g p) (g q) ≤ ∑ j, C * dist (ratio n p j) (ratio n q j) := by
  have h' {r} (hr : r ≤ n) (hle : p ⊓ q ≤ r) :
      dist (g r) (g (p ⊓ q)) ≤ ∑ j, C * (ratio n r j - ratio n (p ⊓ q) j) := by
    simpa [Real.dist_eq] using sum_bounds hn hle g (fun _ => 0) (C := C)
      (fun k hk j => by simpa using h k (hk.2.trans hr) j)
  refine (dist_triangle_right _ _ _).trans ((add_le_add
    (h' hp inf_le_left) (h' hq inf_le_right)).trans ?_)
  rw [← Finset.sum_add_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_add, ratio_inf, Real.dist_eq]
  congr 1
  rcases le_total (ratio n p j) (ratio n q j) with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

omit [Fintype κ]

lemma clip_eq (ht : t ∈ Icc (0:ℝ) 1) : clip t = t := by simp [clip, ht.1, ht.2]

private lemma clip_mem (t) : clip t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩

private lemma clip_dist (t t') : dist (clip t) (clip t') ≤ dist t t' := by
  unfold clip
  rw [Real.dist_eq, Real.dist_eq]
  exact (abs_max_sub_max_le_max ..).trans (max_le (by simp)
    ((abs_min_sub_min_le_max ..).trans (max_le le_rfl (by simp))))

lemma floor_le (n : κ → ℕ) (t) : floor n t ≤ n := by
  intro j
  have h : clip t * n j ≤ (n j : ℝ) := mul_le_of_le_one_left (by positivity) (clip_mem t).2
  simpa [floor] using Nat.floor_mono h

private lemma floor_mono (n : κ → ℕ) (ht : t ≤ t') : floor n t ≤ floor n t' := by
  intro j
  unfold floor clip
  exact Nat.floor_mono (by gcongr)

lemma floor_approx {l : Filter S} (hN : ∀ j, Tendsto (fun s => N s j) l atTop) (t : ℝ) :
    Approx l N (fun s => floor (N s) t) (clip t) := by
  refine ⟨Eventually.of_forall (fun s => floor_le _ _), ?_⟩
  intro j
  have hb : Tendsto (fun s => (N s j : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp (hN j)
  have h : Tendsto (fun s => clip t - 1 / N s j) l (𝓝 (clip t)) := by
    simpa using (hb.const_div_atTop 1).const_sub (clip t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with s hs
    rw [ratio, le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']
    exact (sub_le_iff_le_add).mpr (Nat.lt_floor_add_one _).le
  · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with s hs
    rw [ratio, div_le_iff₀ hs]
    exact Nat.floor_le (mul_nonneg (clip_mem t).1 hs.le)

end

lemma real_lim (u : Ultrafilter S) {g : S → ℝ} {C}
    (h : ∀ᶠ s in u, ‖g s‖ ≤ C) :
    Tendsto g u (𝓝 (limUnder u g)) := by
  have hle : ↑(u.map g) ≤ 𝓟 (Metric.closedBall (0:ℝ) C) := by
    apply le_principal_iff.mpr
    change ∀ᶠ s in u, g s ∈ Metric.closedBall 0 C
    simpa using h
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds _ hle
  exact tendsto_nhds_limUnder ⟨x,hx⟩

namespace Evolution
variable (E : Evolution (u : Filter S) N f)
include E

omit [Fintype κ] in
lemma floor_lim (x : X) (t : ℝ) :
    Tendsto (fun s => f s x (floor (N s) t)) u (𝓝 (limit u N f (x,t))) := by
  obtain ⟨C,h⟩ := E.bound x
  exact real_lim _ (h.mono fun _ hs => hs _ (floor_le _ _))

lemma eventually_pos : ∀ᶠ s in u, ∀ j, 0 < N s j :=
  eventually_all.mpr fun j => (E.big j).eventually (eventually_gt_atTop 0)

private lemma joint (r : ℝ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ s in u, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ∀ p ≤ N s, ∀ q ≤ N s, dist (f s x p) (f s y q) ≤
        C * dist x y + ∑ j, D * dist (ratio (N s) p j) (ratio (N s) q j) := by
  obtain ⟨C,hC,h⟩ := E.lip r
  obtain ⟨D,hD,h'⟩ := E.diff r
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [h,h',E.eventually_pos] with s hs hs' hn x y hx hy p hp q hq
  exact (dist_triangle _ (f s y p) _).trans (add_le_add (hs _ hp x y hx hy)
    (dist_bound hn hp hq _ (hs' y hy)))

lemma lip_limit : LocallyLipschitz (limit u N f) := by
  intro z
  obtain ⟨r,hr⟩ := exists_gt ‖z.1‖
  obtain ⟨C,D,hC,hD,h⟩ := E.joint r
  refine ⟨⟨C + ∑ _ : κ, D, add_nonneg hC (Finset.sum_nonneg fun _ _ => hD)⟩, {w | ‖w.1‖ ≤ r},
    continuous_fst.norm.continuousAt.preimage_mem_nhds (ge_mem_nhds hr),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro ⟨x,t⟩ hx ⟨y,t'⟩ hy
  calc
    _ ≤ C * dist x y + ∑ _ : κ, D * dist (clip t) (clip t') := by
      have at₁ := floor_approx E.big t
      have at₂ := floor_approx E.big t'
      refine le_of_tendsto_of_tendsto ((E.floor_lim _ _).dist (E.floor_lim _ _))
        (tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ =>
          ((at₁.lim j).dist (at₂.lim j)).const_mul D)) ?_
      filter_upwards [h, at₁.le, at₂.le] with s hs h₁ h₂ using hs x y hx hy _ h₁ _ h₂
    _ ≤ _ := by
      change _ ≤ (C + ∑ _ : κ, D) * max (dist x y) (dist t t')
      rw [add_mul, Finset.sum_mul]
      gcongr
      · exact le_max_left ..
      · exact (clip_dist ..).trans (le_max_right ..)

variable {x : X} {t : ℝ}

lemma tendsto {p : S → κ → ℕ} {y : S → X} (ht : t ∈ Icc (0:ℝ) 1)
    (hp : Approx (u : Filter S) N p t) (hy : Tendsto y u (𝓝 x)) :
    Tendsto (fun s => f s (y s) (p s)) u (𝓝 (limit u N f (x,t))) := by
  have hq := floor_approx E.big t
  rw [clip_eq ht] at hq
  obtain ⟨r,hr⟩ := exists_gt ‖x‖
  obtain ⟨C,D,_,_,h⟩ := E.joint r
  apply (E.floor_lim x t).congr_dist
  have H := ((tendsto_const_nhds (x := x)).dist hy).const_mul C |>.add
    (tendsto_finsetSum Finset.univ fun j _ => ((hq.lim j).dist (hp.lim j)).const_mul D)
  simp only [dist_self, mul_zero, Finset.sum_const_zero, add_zero] at H
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ H
  filter_upwards [h,hq.le,hp.le,hy.norm.eventually (ge_mem_nhds hr)]
    with s hs h₁ h₂ h₃ using hs _ _ hr.le h₃ _ h₁ _ h₂

omit E in
private lemma uniform {good : S → (κ → ℕ) → Prop}
    (h : ∀ p, Approx (u : Filter S) N p t → ∀ᶠ s in u, good s (p s)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in u, ∀ q ≤ N s,
      (∀ j, dist (ratio (N s) q j) t < δ) → good s q := by
  classical
  by_contra! hh
  let bad (s : S) := {q | q ≤ N s ∧ ¬good s q}
  let d s q := dist (ratio (N s) q) (fun _ => t)
  have H s := (bad s).exists_min_image (d s)
    ((finite _).subset fun _ h => h.1)
  choose! p hp using H
  have close (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ s in u, p s ∈ bad s ∧ d s (p s) < δ := by
    filter_upwards [hh δ hδ] with s hs
    obtain ⟨q,hq,hc,hg⟩ := hs
    have qb : q ∈ bad s := ⟨hq,hg⟩
    obtain ⟨h₁,h₂⟩ := hp s ⟨q,qb⟩
    exact ⟨h₁, (h₂ _ qb).trans_lt ((dist_pi_lt_iff hδ).mpr hc)⟩
  have pb := (close 1 one_pos).mono fun s hs => hs.1
  have pa : Approx (u : Filter S) N p t :=
    ⟨pb.mono (fun _ hs => hs.1), fun j => Metric.tendsto_nhds.mpr fun δ hδ =>
      (close δ hδ).mono fun _ hs => (dist_pi_lt_iff hδ).mp hs.2 j⟩
  obtain ⟨_,hs,hg⟩ := (pb.and (h p pa)).exists
  exact hs.2 hg

/-- If all normalized coordinate increments have limits when evaluated
at states with counts approaching t, the time derivative at a
differentiable point is the sum of these limits. -/
theorem time_derivative [NormedSpace ℝ X] (ht : t ∈ Ico (0:ℝ) 1)
    {d : X × ℝ →L[ℝ] ℝ} (hd : HasFDerivAt (limit u N f) d (x,t))
    (c : κ → ℝ)
    (hc : ∀ p, Approx (u : Filter S) N p t → ∀ j,
      Tendsto (fun s => difference (f s x) (N s) (p s) j) u (𝓝 (c j))) :
    d (0,1) = ∑ j, c j := by
  suffices ∀ ε : ℝ, 0 < ε → |d (0,1) - ∑ j, c j| ≤ (1 + Fintype.card κ) * ε by
    have hlim : Tendsto (fun ε : ℝ => (1 + Fintype.card κ) * ε) (𝓝[>] 0) (𝓝 0) :=
      by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        (tendsto_id (x := 𝓝 0))).const_mul (1 + (Fintype.card κ:ℝ))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hlim
      (eventually_mem_nhdsWithin.mono this)))
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := uniform (u := u) (N := N) (t := t)
    (good := fun s q => ∀ j, |difference (f s x) (N s) q j - c j| ≤ ε)
    fun p hp => eventually_all.mpr fun j =>
      ((hc p hp j).eventually (Metric.closedBall_mem_nhds _ hε))
  obtain ⟨t',hgt,h1,h2,hd'⟩ := ((eventually_mem_nhdsWithin (s := Ioi t) (a := t)).and
    (((ge_mem_nhds ht.2).and
      ((show ∀ᶠ t' in 𝓝 t, dist t' t < δ from Metric.ball_mem_nhds t hδ).and
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        (hd.isLittleO.bound hε)))).filter_mono nhdsWithin_le_nhds)).exists
  change t < t' at hgt
  have htu := sub_pos.mpr hgt
  have hp := floor_approx E.big t
  have hq := floor_approx E.big t'
  rw [clip_eq ⟨ht.1,ht.2.le⟩] at hp
  rw [clip_eq ⟨ht.1.trans hgt.le,h1⟩] at hq
  have hlim : |limit u N f (x,t') - limit u N f (x,t) - ∑ j, c j * (t' - t)| ≤
      ∑ _ : κ, ε * (t' - t) := by
    refine le_of_tendsto_of_tendsto (((E.floor_lim _ _).sub (E.floor_lim _ _)).sub
      (tendsto_finsetSum _ fun j _ => ((hq.lim j).sub (hp.lim j)).const_mul _)).abs
      (tendsto_finsetSum _ fun j _ => ((hq.lim j).sub (hp.lim j)).const_mul _) ?_
    have hup := eventually_all.mpr fun j => (hp.lim j).eventually
      (lt_mem_nhds (show t - δ < t by linarith))
    have huq := eventually_all.mpr fun j => (hq.lim j).eventually
      (gt_mem_nhds (show t' < t + δ by rw [Real.dist_eq, abs_lt] at h2; linarith))
    filter_upwards [h,hup,huq,hq.le,E.eventually_pos] with s hs hps hqs hle hn
    refine sum_bounds hn (floor_mono _ hgt.le) _ _ fun k hk => hs k (hk.2.trans hle) ?_
    intro j
    rw [Real.dist_eq, abs_lt, neg_lt_sub_iff_lt_add, sub_lt_iff_lt_add']
    constructor
    · rw [← sub_lt_iff_lt_add']
      refine (hps j).trans_le ?_
      unfold ratio; gcongr; exact hk.1 j
    · refine lt_of_le_of_lt ?_ (hqs j)
      unfold ratio; gcongr; exact hk.2 j
  rw [id_eq, show (x,t') - (x,t) = (t'-t) • (0,1) by ext <;> simp,
    map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos htu, Prod.norm_def] at hd'
  simp only [smul_eq_mul, norm_zero, norm_one, sup_of_le_right zero_le_one,
    mul_one] at hd'
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlim
  apply (mul_le_mul_iff_of_pos_right htu).mp
  rw [← abs_of_pos htu, ← abs_mul, abs_of_pos htu]
  rw [abs_le] at hd' hlim ⊢
  constructor <;> linarith only [hd',hlim]

end Evolution

omit [Fintype κ]

lemma Approx.zero (l : Filter S) (N : S → κ → ℕ) :
    Approx l N 0 0 := by
  exact ⟨Eventually.of_forall (fun _ _ => Nat.zero_le _), fun _ => by
    simpa [ratio] using tendsto_const_nhds (x := (0:ℝ)) (f := l)⟩

lemma Approx.one {l : Filter S} (hN : ∀ j, Tendsto (fun s => N s j) l atTop) :
    Approx l N N 1 := by
  refine ⟨Eventually.of_forall (fun _ => le_rfl), fun j => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(hN j).eventually (eventually_gt_atTop 0)] with s hs using
    (div_self (by positivity : (N s j : ℝ) ≠ 0)).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Discrete
