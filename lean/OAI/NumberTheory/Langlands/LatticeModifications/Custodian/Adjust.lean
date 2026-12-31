module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Episode

/-!
# Price adjustment

Raise a live payer fee slightly so that:

* clearing at the original fee guarantees coverage of a full
  battery at the new one: put the latter above a hot fee;
* there's a robust width cushion.

No assertion that the new fee is itself hot.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter
open Pillar (Orchard addC)
open scoped Topology

variable {σ : Type} {O : Orchard σ} {x y : σ → ℝ} {a b : O.Fee}

/-- Width cushion factor, robust near the given pigments. -/
def Margin (O : Orchard σ) (x y : σ → ℝ) (a b : O.Fee) (m : ℝ) : Prop :=
  1 ≤ m ∧ ∀ᶠ v in 𝓝 (x,y),
    O.weak v.2 b ∧ O.weak (m • v.2 - v.1) (m • b - a)

private lemma offset (s : O.Sound) {c} (hc : c ∈ O.costs) (hb : b ∈ O.costs) (t : ℝ) :
    ∃ r : ℝ, t • b ≤ addC c r := by
  obtain ⟨r, _, hr⟩ := s.bounded (O.costs.sub_mem (O.costs.smul_mem t hb) hc)
  exact ⟨r, fun i => sub_le_iff_le_add'.mp (hr i)⟩

private lemma start (x : σ → ℝ) (s : O.Sound) (ha : O.Valid a) (hb : O.Live y b) :
    ∃ (t : ℝ) (c : O.Fee), 1 ≤ t ∧ t • b ≤ c ∧
      O.hot (t • y) c ∧ O.hot (t • y - x) (c - a) := by
  obtain ⟨t, ht, d, hd, hi, hj⟩ :=
    ((eventually_ge_atTop 1).and (s.carry hb.wide (O.costs.neg_mem ha.mem) (-x))).exists
  obtain ⟨r, low⟩ := offset s hd.mem hb.mem t
  refine ⟨t, _, ht, low, s.hot_shift hi _, ?_⟩
  have eq : addC d r - a = addC (-a + d) r :=
    funext fun i => show d i + r - a i = -a i + d i + r by ring
  rw [eq, sub_eq_neg_add]
  exact s.hot_shift hj _

private lemma mix (s : O.Sound) (hb : O.weak y b)
    {t : ℝ} {c} (hi : O.hot (t • y) c) (hj : O.hot (t • y - x) (c - a))
    {m : ℝ} (hm : 1 ≤ m) (mt : t ≤ m) :
    Margin O x y a (m⁻¹ • ((m - t) • b + c)) m := by
  have mp : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have go : Tendsto (fun v => m • v.2 - (m-t) • y)
      (𝓝 (x, y)) (𝓝 (t • y)) := by
    have cont : Continuous (fun v : (σ → ℝ) × (σ → ℝ) => m • v.2 - (m-t) • y) :=
      by fun_prop
    simpa only [sub_smul, sub_sub_cancel] using cont.tendsto (x,y)

  refine ⟨hm, ?_⟩
  filter_upwards [go.eventually (s.hot_nhds hi),
    (go.sub (continuous_fst.tendsto _)).eventually (s.hot_nhds hj)]
    with v h k
  have base := s.weak_smul hb (sub_nonneg.mpr mt)
  constructor
  · have p := s.weak_add base (s.hot_weak h)
    rw [add_sub_cancel] at p
    simpa only [inv_smul_smul₀ mp.ne'] using s.weak_smul p (inv_nonneg.mpr mp.le)
  · have p := s.weak_add base (s.hot_weak k)
    rw [← add_sub_assoc, add_sub_cancel, ← add_sub_assoc] at p
    rwa [smul_inv_smul₀ mp.ne']


private lemma tune (x : σ → ℝ) (s : O.Sound) (ha : O.Valid a) (hb : O.Live y b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℝ) (b' : O.Fee), b ≤ b' ∧ b' ≤ addC b ε ∧ O.Live y b' ∧ Margin O x y a b' m := by
  obtain ⟨t, c, ht, low, hi, hj⟩ := start x s ha hb
  obtain ⟨D, _, hd⟩ := s.bounded (O.costs.sub_mem (s.mem (s.hot_weak hi))
    (O.costs.smul_mem t hb.mem))
  let m := max t (D / ε)
  have hm := ht.trans (le_max_left t (D / ε))
  have mp : 0 < m := lt_of_lt_of_le zero_lt_one hm
  let b' := m⁻¹ • ((m - t) • b + c)
  have lo : b ≤ b' := by
    intro i
    change b i ≤ m⁻¹ * ((m-t) * b i + c i)
    rw [le_inv_mul_iff₀ mp, sub_mul]
    have : t * b i ≤ c i := low i
    linarith
  have up : b' ≤ addC b ε := by
    intro i
    change m⁻¹ * ((m-t) * b i + c i) ≤ b i + ε
    rw [inv_mul_le_iff₀ mp, sub_mul, mul_add]
    have : c i - t * b i ≤ m * ε := (hd i).trans ((div_le_iff₀ he).mp (le_max_right ..))
    linarith
  have h := mix s hb.weak hi hj hm (le_max_left ..)
  have w := h.2.self_of_nhds.1
  exact ⟨m, b', lo, up, ⟨hb.wide, hb.valid.up (s.mem w) lo, w⟩, h⟩


lemma adjust (x : σ → ℝ) (s : O.Sound) (ha : O.Valid a) (hb : O.Live y b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℝ) (b₀ b' : O.Fee), b ≤ b₀ ∧ b₀ ≤ b' ∧ b' ≤ addC b ε ∧
      O.hot y b₀ ∧ O.Live y b' ∧ Margin O x y a b' m := by
  obtain ⟨b₀, hot, low, up, _⟩ := s.hot_raise hb.wide hb.weak (half_pos he)
  have live : O.Live y b₀ :=
    ⟨hb.wide, hb.valid.up (s.mem (s.hot_weak hot)) low, s.hot_weak hot⟩
  obtain ⟨m, b', lo, hi, w, h⟩ := tune x s ha live (half_pos he)
  refine ⟨m, b₀, b', low, lo, hi.trans ?_, hot, w, h⟩
  simpa only [← Orchard.addC_add, add_halves] using
    Orchard.addC_mono up (le_refl (ε/2))

lemma trim_slab {w r g : ℝ} (hw : 0 < w) (hr : r < w * g) :
    ∃ u : ℝ, 0 < u ∧ u < w ∧ r < u * g := by
  have go : Tendsto (fun t => t * g) (𝓝[<] w) (𝓝 (w * g)) :=
    (tendsto_id'.mpr nhdsWithin_le_nhds).mul_const g
  have lt : ∀ᶠ t in 𝓝[<] w, t < w := self_mem_nhdsWithin
  exact (((eventually_gt_nhds hw).filter_mono nhdsWithin_le_nhds).and
    (lt.and (go.eventually (eventually_gt_nhds hr)))).exists


lemma adjust_slab (x : σ → ℝ) (s : O.Sound) (ha : O.Valid a) (hb : O.Live y b)
    {w r g : ℝ} (hw : 0 < w) (hr : r < w * g) :
    ∃ (u m : ℝ) (b₀ b' : O.Fee), 0 < u ∧ r < u * g ∧ b ≤ b₀ ∧ b₀ ≤ b' ∧
      addC (a+b') u ≤ addC (a+b) w ∧
      O.hot y b₀ ∧ O.Live y b' ∧ Margin O x y a b' m := by
  obtain ⟨u, hu, lt, h⟩ := trim_slab hw hr
  obtain ⟨m, b₀, b', le, le', up, hot, live, margin⟩ :=
    adjust x s ha hb (sub_pos.mpr lt)
  refine ⟨u,m,b₀,b',hu,h,le,le', ?_, hot, live, margin⟩
  intro i
  have step : b' i + u ≤ b i + w :=
    le_sub_iff_add_le.mp (by rw [add_sub_assoc]; exact up i)
  change a i + b' i + u ≤ a i + b i + w
  rw [add_assoc, add_assoc]
  exact add_le_add le_rfl step

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
