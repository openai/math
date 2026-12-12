module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Screening

Part of the proof of *Arithmetic estimates* §G.4. Discrete-to-continuous minimization
with an estimate on transmission length. An earlier argument used crossed midpoints. Here we estimate chord lengths as `t → 0`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Filter Topology OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [Space X]

/-- Closed convex domain with isometric flow. -/
public structure Stage (X : Type*) [MetricSpace X] [Space X] where
  D : Set X
  complete : IsComplete D
  convex : Geoconvex D
  g : ℝ → X → X
  iso (s : ℝ) : Isometry (g s)
  zero (x : X) : g 0 x = x
  add (s t : ℝ) (x : X) : g (s + t) x = g s (g t x)
  invariant (s : ℝ) : Set.MapsTo (g s) D D
  cont (x : X) : Continuous fun s => g s x

namespace Stage

variable (m : Stage X)

/-- Regularized node with speed-squared support. Here `r` is a
parameter of the regularization, **not** macro scale. -/
public structure Smooth (r p : ℝ) (a w : X) : Prop where
  mem : w ∈ m.D
  near : dist a w ≤ p / r
  displ (s : ℝ) : dist w (m.g s w) ≤ dist a (m.g s a)
  support (s : ℝ) {y : X} (hy : y ∈ m.D) {v u : ℝ}
    (hv : Tendsto (fun h => dist (m.g s w) (m.g h (m.g s w)) / h) (𝓝[>] 0) (𝓝 v))
    (hu : Tendsto (fun h => dist y (m.g h y) / h) (𝓝[>] 0) (𝓝 u)) :
    v ^ 2 ≤ u ^ 2 + 2 * r * p * dist (m.g s w) y

variable {r p h : ℝ} {a x : X}

private def fee (r : ℝ) (a : X) (h : ℝ) (x : X) : ℝ :=
  dist a x ^ 2 + (dist x (m.g h x) / h) ^ 2 / r ^ 2

private theorem sq_le_fee :
    dist a x ^ 2 ≤ m.fee r a h x :=
  le_add_of_nonneg_right (by positivity)

private theorem continuous_fee : Continuous (m.fee r a h) := by
  unfold fee
  have := (m.iso h).continuous
  fun_prop

private theorem quad : Quad m.D (m.fee r a h) := by
  intro b _ c _ t
  unfold fee
  rw [(m.iso h).map_chord]
  have hd : dist (chord b c t) (chord (m.g h b) (m.g h c) t) ^ 2 ≤
      (1 - (t : ℝ)) * dist b (m.g h b) ^ 2 + t * dist c (m.g h c) ^ 2 := by
    apply (pow_le_pow_left₀ dist_nonneg (dist_chord_le ..) 2).trans
    have h0 := t.property.1
    have h1 := sub_nonneg.mpr t.property.2
    linear_combination t * (1 - t) * sq_nonneg (dist b (m.g h b) - dist c (m.g h c))
  linear_combination cn b c t a + hd / h^2 / r^2

private structure Minim (r : ℝ) (a : X) (h : ℝ) (x : X) : Prop where
  mem : x ∈ m.D
  vari : ∀ {y}, y ∈ m.D → m.fee r a h x + dist x y ^ 2 ≤ m.fee r a h y

private theorem exists_minim (ha : a ∈ m.D) (r h : ℝ) : ∃ x, m.Minim r a h x := by
  obtain ⟨x, hx, hmin⟩ :=
    (m.quad (a := a) (r := r) (h := h)).exists_min m.convex m.complete ⟨a, ha⟩
      ⟨0, by rintro _ ⟨y, -, rfl⟩; exact (sq_nonneg _).trans m.sq_le_fee⟩
      fun _ => m.complete.isClosed.inter (isClosed_le m.continuous_fee continuous_const)
  exact ⟨x, hx, fun hy => m.quad.variance m.convex hx hmin hy⟩

private theorem fee_shift (s : ℝ) (y : X) :
    m.fee r (m.g s a) h (m.g s y) = m.fee r a h y := by
  have : m.g h (m.g s y) = m.g s (m.g h y) := by rw [← m.add, add_comm, m.add]
  rw [fee, this, (m.iso s).dist_eq, (m.iso s).dist_eq]
  rfl

namespace Minim

variable {m}

private theorem shift (hx : m.Minim r a h x) (s : ℝ) :
    m.Minim r (m.g s a) h (m.g s x) := by
  refine ⟨m.invariant s hx.mem, fun {y} hy => ?_⟩
  have : y = m.g s (m.g (-s) y) := by rw [← m.add, add_neg_cancel, m.zero]
  rw [this, m.fee_shift, m.fee_shift, (m.iso s).dist_eq]
  exact hx.vari (m.invariant _ hy)

private theorem displ (hx : m.Minim r a h x) (s : ℝ) :
    dist x (m.g s x) ≤ dist a (m.g s a) := by
  have h1 := hx.vari (m.invariant s hx.mem)
  have h2 := (hx.shift s).vari hx.mem
  have h3 := cross_le a (m.g s a) x (m.g s x)
  rw [dist_comm (m.g s x) x] at h2
  unfold fee at h1 h2
  unfold cross at h3
  by_contra! ht
  refine (mul_lt_mul_of_pos_right ht (lt_of_le_of_lt dist_nonneg ht)).not_ge ?_
  linear_combination h1 / 2 + h2 / 2 + h3

private theorem fee_le (hx : m.Minim r a h x) {y : X} (hy : y ∈ m.D) :
    m.fee r a h x ≤ m.fee r a h y :=
  le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hx.vari hy)

/-- First variation toward `y`. -/
private theorem edge (hx : m.Minim r a h x) (hr : 0 < r) (hh : 0 < h)
    {y : X} (hy : y ∈ m.D) :
    0 ≤ (r * h) ^ 2 * (dist a y ^ 2 - dist a x ^ 2 - dist x y ^ 2)
      + 2 * (cross x (m.g h x) y (m.g h y) - dist x (m.g h x) ^ 2) := by
  have fee_id (z : X) : (r * h) ^ 2 * m.fee r a h z =
      (r * h) ^ 2 * dist a z ^ 2 + dist z (m.g h z) ^ 2 := by
    unfold fee
    field_simp
  suffices aux : ∀ A B : ℝ, (∀ t : I, 0 ≤ (t : ℝ) * (A + t * B)) → 0 ≤ A by
    refine aux _ (dist x (m.g h x) ^ 2 + dist y (m.g h y) ^ 2 -
      2 * cross x (m.g h x) y (m.g h y)) (fun t => ?_)
    have hv := mul_le_mul_of_nonneg_left (hx.vari (m.convex hx.mem hy t)) (sq_nonneg (r * h))
    rw [mul_add, fee_id, fee_id, (m.iso h).map_chord, dist_comm x (chord ..),
      dist_chord_left] at hv
    linear_combination hv + (r * h)^2 * cn x y t a + cn_joint x (m.g h x) y (m.g h y) t
  intro A B hyp
  have ht : Tendsto (fun t => A + t * B) (𝓝[>] 0) (𝓝 (A + 0 * B)) :=
    tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _)
  rw [zero_mul, add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht'
  exact nonneg_of_mul_nonneg_right (hyp ⟨t, ht'.1.le, ht'.2⟩) ht'.1

private theorem recurrence (hx : m.Minim r a h x) (hr : 0 < r) (hh : 0 < h)
    {K : Set X} (hK : K ⊆ m.D) (ha : a ∈ K)
    (hp : ∀ z, Projects K z (project K z)) :
    (2 + (r * h) ^ 2) * dist x (project K x) ≤
      dist (m.g h x) (project K (m.g h x)) + dist (m.g (-h) x) (project K (m.g (-h) x)) := by
  let y := project K x
  have neighbor (z : X) :
      dist z y ^ 2 - dist z x ^ 2 + dist x y ^ 2 ≤
      2 * dist z (project K z) * dist x y := by
    have h1 := cross_le z (project K z) x y
    have h2 : dist x y ^ 2 + dist (project K z) y ^ 2 ≤ dist (project K z) x ^ 2 := by
      rw [dist_comm (project K z), dist_comm (project K z)]
      exact (hp x).sq_le (hp z).mem
    unfold cross at h1
    linear_combination h2 + 2 * h1
  have hA : dist x y ^ 2 + dist a y ^ 2 ≤ dist a x ^ 2 := by
    rw [dist_comm a y, dist_comm a x]
    exact (hp x).sq_le ha
  have he := hx.edge hr hh (y := y) (hK (hp x).mem)
  have hm (z) : dist x (m.g h z) = dist (m.g (-h) x) z := by
    rw [← (m.iso h).dist_eq (m.g (-h) x), ← m.add, add_neg_cancel, m.zero]
  rw [cross, (m.iso h).dist_eq, hm y] at he
  rcases (show 0 ≤ dist x y from dist_nonneg).eq_or_lt with hxy | hxy
  · change (2 + (r * h) ^ 2) * dist x y ≤ _
    rw [← hxy, mul_zero]
    positivity
  have hP := neighbor (m.g h x)
  have hM := neighbor (m.g (-h) x)
  rw [dist_comm (m.g h x) x] at hP
  rw [← hm x] at hM
  apply le_of_mul_le_mul_right _ (show 0 < 2 * dist x y by positivity)
  change (2 + (r * h) ^ 2) * dist x y * _ ≤ _
  linear_combination he + hP + hM + (r*h)^2 * hA

end Minim

private theorem shield {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (hr : 0 < r)
    (hh : 0 < h) (hsmall : r * h ≤ 1) (hhk : h ≤ k)
    {f : ℝ → ℝ} (hf : Continuous f) (bound : ∀ s : ℝ, |s| ≤ 2 * k → f s ≤ C)
    (step : ∀ s : ℝ, |s| ≤ k →
      (2 + (r * h) ^ 2) * f s ≤ f (h + s) + f (-h + s)) :
    f 0 ≤ 2 * C * Real.exp (- (r * k / 2)) := by
  let E (s : ℝ) := Real.exp (r * (s - k) / 2)
  let b (s : ℝ) := C * (E s + E (-s))
  have enn (s) : 0 ≤ E s := (Real.exp_pos _).le
  have outside (s : ℝ) (hs : k ≤ s) : 1 ≤ E s := by
    have := sub_nonneg.mpr hs
    exact Real.one_le_exp (by positivity)
  have oneSide (s : ℝ) : E (h + s) + E (-h + s) ≤ (2 + (r * h) ^ 2) * E s := by
    have hp : |r * h / 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      linarith only [hsmall]
    have hh' := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hp)).2
    have hh'' := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -(r*h/2))
      (by rwa [abs_neg]))).2
    unfold E
    rw [show r * (h + s - k) / 2 = r*h/2 + r*(s-k)/2 by ring,
      show r * (-h + s - k) / 2 = -(r*h/2) + r*(s-k)/2 by ring,
      Real.exp_add, Real.exp_add, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (enn s)
    linear_combination hh' + hh'' + sq_nonneg (r*h) / 2
  have hb (s) : b (h + s) + b (-h + s) ≤ (2 + (r*h)^2) * b s := by
    unfold b
    rw [neg_add, neg_add (-h), neg_neg]
    linear_combination C * (oneSide s + oneSide (-s))
  let g (s : ℝ) := f s - b s
  let R := Set.Icc (-(2 * k)) (2 * k)
  have hz : 0 ∈ R := abs_le.mp (by rw [abs_zero]; positivity)
  have cg : Continuous g := by unfold g b E; fun_prop
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hz⟩ cg.continuousOn
  suffices suff : g s ≤ 0 by
    have : f 0 ≤ b 0 := sub_nonpos.mp ((hm hz).trans suff)
    simpa only [b, E, neg_zero, zero_sub, mul_neg, neg_div,
      ← two_mul, ← mul_assoc, mul_comm C 2] using this
  by_cases hsk : |s| ≤ k
  · have hp : g (h + s) ≤ g s := hm (by
      constructor <;> linarith only [abs_le.mp hsk, hh, hhk])
    have hn : g (-h + s) ≤ g s := hm (by
      constructor <;> linarith only [abs_le.mp hsk, hh, hhk])
    apply nonpos_of_mul_nonpos_right _ (show 0 < (r * h)^2 by positivity)
    unfold g at hp hn ⊢
    linear_combination step s hsk + hb s + hp + hn
  · apply sub_nonpos.mpr
    apply (bound _ (abs_le.mpr hs)).trans
    apply le_mul_of_one_le_right hC
    rcases le_abs.mp (le_of_not_ge hsk) with hge | hge
    · exact (outside _ hge).trans (le_add_of_nonneg_right (enn _))
    · exact (outside _ hge).trans (le_add_of_nonneg_left (enn _))

private theorem Minim.shield_dist {m : Stage X} (hx : m.Minim r a h x)
    {k : ℝ} (hk : 0 < k) (hr : 0 < r) (hh : 0 < h)
    (hsmall : r * h ≤ 1) (hhk : h ≤ k)
    {K : Set X} (hK : K ⊆ m.D) (hg : Geoconvex K) (hc : IsComplete K)
    (ha : ∀ s : ℝ, |s| ≤ 2 * k → m.g s a ∈ K) :
    dist x (project K x) ≤ 2 * dist a x * Real.exp (-(r * k / 2)) := by
  have hne : K.Nonempty := ⟨_, ha 0 (by rw [abs_zero]; positivity)⟩
  have hp := hg.projects hc hne
  have cf : Continuous (fun s => dist (m.g s x) (project K (m.g s x))) :=
    (m.cont _).dist ((hg.lipschitz_project hc hne).continuous.comp (m.cont _))
  suffices dist (m.g 0 x) (project K (m.g 0 x)) ≤
      2 * dist a x * Real.exp (-(r * k / 2)) by rwa [m.zero] at this
  apply shield hk dist_nonneg hr hh hsmall hhk cf
  · intro s hs
    refine ((hp _).dist_le (ha s hs)).trans ?_
    rw [(m.iso s).dist_eq, dist_comm]
  · intro s hs
    rw [m.add, m.add]
    exact (hx.shift s).recurrence hr hh hK (ha _ (hs.trans (by linarith only [hk]))) hp

/-! Pass to the dyadic limit. -/

private def pitch (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

private theorem pitch_pos (n : ℕ) : 0 < pitch n := by
  unfold pitch; positivity

private theorem pitch_lim : Tendsto pitch atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem pitch_right : Tendsto pitch atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨pitch_lim, .of_forall pitch_pos⟩

private theorem mono_fee (x : X) : Monotone (fun n => m.fee r a (pitch n) x) := by
  refine monotone_nat_of_le_succ ?_
  intro n
  have pn := pitch_pos n
  have pn' := pitch_pos (n+1)
  unfold fee
  gcongr 3
  have hp : pitch n = pitch (n+1) + pitch (n+1) := by
    unfold pitch; rw [pow_succ]; ring
  rw [div_le_div_iff₀ pn pn', hp, m.add]
  have hd := dist_triangle x (m.g (pitch (n+1)) x)
    (m.g (pitch (n+1)) (m.g (pitch (n+1)) x))
  rw [(m.iso _).dist_eq] at hd
  linear_combination pitch (n+1) * hd

private theorem converges (z : ℕ → X) (hz : ∀ n, m.Minim r a (pitch n) (z n))
    {C : ℝ} (hc : ∀ n, m.fee r a (pitch n) (z n) ≤ C) :
    ∃ w ∈ m.D, Tendsto z atTop (𝓝 w) := by
  suffices CauchySeq z from m.complete (map z atTop) this
    (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem fun n _ => (hz n).mem)))
  let u n := m.fee r a (pitch n) (z n)
  have hb : BddAbove (Set.range u) := ⟨C, Set.forall_mem_range.mpr hc⟩
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (f := u) (sub_lt_self (⨆ n, u n) (sq_pos_of_pos hε))
  use n
  intro j hj
  have hx : u n + dist (z n) (z j) ^ 2 ≤ ⨆ n, u n :=
    ((hz n).vari (hz j).mem).trans ((m.mono_fee _ hj).trans (le_ciSup hb j))
  rw [dist_comm]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  linear_combination hn + hx

private theorem tendsto_fee {v : ℝ}
    (hv : Tendsto (fun h => dist x (m.g h x) / h) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun n => m.fee r a (pitch n) x) atTop (𝓝 (dist a x ^ 2 + v ^ 2 / r ^ 2)) :=
  tendsto_const_nhds.add (((hv.comp pitch_right).pow 2).div_const _)

private theorem speed_le {z : ℕ → X} (hz : ∀ n, m.Minim r a (pitch n) (z n))
    (hx : Tendsto z atTop (𝓝 x)) (hr : 0 < r) (hp : dist a x ≤ p / r)
    {y : X} (hy : y ∈ m.D) {v u : ℝ}
    (hv : Tendsto (fun h => dist x (m.g h x) / h) (𝓝[>] 0) (𝓝 v))
    (hu : Tendsto (fun h => dist y (m.g h y) / h) (𝓝[>] 0) (𝓝 u)) :
    v ^ 2 ≤ u ^ 2 + 2 * r * p * dist x y := by
  have hlim : dist a x ^ 2 + v ^ 2 / r ^ 2 + dist x y ^ 2 ≤
      dist a y ^ 2 + u ^ 2 / r ^ 2 := by
    apply le_of_tendsto ((m.tendsto_fee hv).add_const _)
    refine .of_forall fun n => ?_
    exact le_of_tendsto_of_tendsto
      (((m.continuous_fee.tendsto _).comp hx).add ((hx.dist tendsto_const_nhds).pow 2))
      (m.tendsto_fee hu)
      ((eventually_ge_atTop n).mono fun j hj =>
        (add_le_add_left (m.mono_fee (z j) hj) _).trans ((hz j).vari hy))
  field_simp at hlim hp
  linear_combination hlim + r^2 * pow_le_pow_left₀ dist_nonneg (dist_triangle a x y) 2 +
    2 * r * dist x y * hp

/-- Yield a test point with speed-squared support. Also: if the reference point
flows within `K` on `[-2k,2k]`, the test point is also almost in `K`,
with exponential gain at rate `r/2`. -/
public theorem screen (ha : a ∈ m.D)
    (hr : 0 < r) (hp : ∀ s : ℝ, dist a (m.g s a) ≤ p * |s|) :
    ∃ w, m.Smooth r p a w ∧
      ∀ {k : ℝ}, 0 < k → ∀ K ⊆ m.D, Geoconvex K → IsComplete K →
        (∀ s : ℝ, |s| ≤ 2 * k → m.g s a ∈ K) →
        ∃ y ∈ K, dist w y ≤ 2 * (p / r) * Real.exp (-(r * k / 2)) := by
  have p0 : 0 ≤ p := by simpa using dist_nonneg.trans (hp 1)
  choose z hz using fun n => m.exists_minim ha r (pitch n)
  have hc (n) : m.fee r a (pitch n) (z n) ≤ (p / r)^2 := by
    apply ((hz n).fee_le ha).trans
    rw [fee, dist_self, zero_pow (by decide), zero_add, div_pow p]
    have := pitch_pos n
    gcongr 2
    rw [div_le_iff₀ this]
    simpa only [abs_of_pos this] using hp (pitch n)
  obtain ⟨w, hw, hlim⟩ := m.converges z hz hc
  have hn : dist a w ≤ p / r := by
    apply le_of_sq_le_sq _ (by positivity)
    exact le_of_tendsto ((tendsto_const_nhds.dist hlim).pow 2)
      (.of_forall fun n => m.sq_le_fee.trans (hc n))
  have gt (s) := (((m.iso s).continuous.tendsto _).comp hlim)
  refine ⟨w, ⟨hw, hn, ?_, ?_⟩, ?_⟩
  · intro s
    exact le_of_tendsto (hlim.dist (gt s)) (.of_forall fun n => (hz n).displ s)
  · intro s y hy v u hv hu
    exact m.speed_le (fun n => (hz n).shift s) (gt s) hr
      (by rwa [(m.iso s).dist_eq]) hy hv hu
  · intro k hk K hK hg hcomplete hzone
    have hne : K.Nonempty := ⟨_, hzone 0 (by rw [abs_zero]; positivity)⟩
    refine ⟨_, (hg.projects hcomplete hne w).mem, le_trans ?_
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (Real.exp_pos _).le)⟩
    refine le_of_tendsto_of_tendsto
      (hlim.dist (((hg.lipschitz_project hcomplete hne).continuous.tendsto _).comp hlim))
      (((tendsto_const_nhds.dist hlim).const_mul 2).mul_const _) ?_
    have hp1 : Tendsto (fun n => r * pitch n) atTop (𝓝 0) := by
      simpa only [mul_zero] using pitch_lim.const_mul r
    filter_upwards [hp1.eventually (ge_mem_nhds one_pos), pitch_lim.eventually (ge_mem_nhds hk)]
      with n h1 h2
    exact (hz n).shield_dist hk hr (pitch_pos _) h1 h2 hK hg hcomplete hzone

end Stage

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
