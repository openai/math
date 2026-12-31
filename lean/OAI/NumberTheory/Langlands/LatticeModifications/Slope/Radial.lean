module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Geometry
import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Tent

/-!
# Midpoint estimates in integral directions

Vary all digits simultaneously by Laurent monomials on a thin annulus,
testing at point 1. The boundary values give infima at aligned depths.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

open Set Filter Topology

variable {α X Y K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {P : Pit α X Y} {p : Y → ℝ} {W : P.Window K} {d : α → ℝ}

def Room (W : P.Window K) (d : α → ℝ) : Set (α → ℝ) :=
  {v | d + v ∈ W.band ∧ d - v ∈ W.band ∧
    d + (2:ℝ) • v ∈ W.band ∧ d - (2:ℝ) • v ∈ W.band}

omit [IsUltrametricDist K] in
lemma room_open [Fintype α] : IsOpen (Room W d) :=
  (W.open_band.preimage (continuous_const.add continuous_id)).inter <|
    (W.open_band.preimage (continuous_const.sub continuous_id)).inter <|
      (W.open_band.preimage (continuous_const.add
        ((continuous_const (y := (2:ℝ))).smul continuous_id))).inter
        (W.open_band.preimage (continuous_const.sub
          ((continuous_const (y := (2:ℝ))).smul continuous_id)))

omit [IsUltrametricDist K] in
lemma room_zero (hd : d ∈ W.band) : 0 ∈ Room W d := by simpa [Room]

def Line (t : ℝ) (n : α → ℤ) (i : α) : ℝ := n i * t

private def ann {t} (ht : Strict K t) : Star K Unit where
  t := t
  pos := ht.pos
  strict := ht.valued
  hole := 0
  inside := by simp
  sep := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  o := 1
  center := by simp
  away := by simp

variable {t : ℝ} {n : α → ℤ}

omit [IsUltrametricDist K] in
private lemma monomial {b z : K} (i : α) (hb : ‖b‖ ≤ W.r d i)
    {u} (hz : ‖z‖ = Real.exp u) (m : ℤ) :
    ‖b * z ^ m‖ ≤ W.r d i * Real.exp (m * u) := by
  rw [norm_mul, norm_zpow, hz]
  have e := Real.exp_log (zpow_pos (Real.exp_pos u) m)
  rw [Real.log_zpow, Real.log_exp] at e
  rw [← e]
  exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

private def delta (b : α → K) (n : α → ℤ) (z : K) (i : α) := b i * (z ^ n i - 1)

private lemma safe {b : α → K} (hd : d ∈ W.band) (hb : ∀ i, ‖b i‖ ≤ W.r d i) (ht : Strict K t)
    (hr : Line t n ∈ Room W d) : (ann ht).Safe (delta b n) where
  shape := .inr ⟨⟨(), rfl⟩, b, n, fun _ _ => rfl⟩
  van := by ext; simp [delta, ann]
  small := by
    intro z hz i
    unfold delta
    rw [mul_sub, mul_one]
    refine usub ?_ ((hb i).trans (W.r_small hd i))
    have l : Real.exp (-(2*t)) ≤ ‖z‖ := by simpa [ann] using hz.2 ()
    obtain ⟨u, hu⟩ : ∃ u, ‖z‖ = Real.exp u :=
      ⟨_, (Real.exp_log ((Real.exp_pos _).trans_le l)).symm⟩
    refine (monomial i (hb i) hu (n i)).trans ?_
    rw [Pit.Window.r, ← Real.exp_add, Real.exp_le_one_iff]
    have h₁ := Real.exp_le_exp.mp (l.trans_eq hu)
    have h₂ : u ≤ 2*t := Real.exp_le_exp.mp (hu.ge.trans hz.1)
    have a := (hr.2.2.1 i).1
    have c := (hr.2.2.2 i).1
    simp only [Line, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at a c
    rcases le_total 0 (n i : ℝ) with h|h
    · linarith [mul_le_mul_of_nonneg_left h₂ h]
    · linarith [mul_le_mul_of_nonpos_left h₁ h]

lemma radial (hw : W.Compared p) (bdd : BddBelow (range p))
    (hd : d ∈ W.band) (ht : Strict K t) (hr : Line t n ∈ Room W d) :
    P.value p W.x (d + Line t n) + P.value p W.x (d - Line t n) ≤ 2 * P.value p W.x d := by
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 2)]
  apply P.le_value (W.band_subset hd)
  intro y hy
  rw [W.central (W.band_closed hd)] at hy
  have step (e : α → ℝ) (u : ℝ) (he : e ∈ W.band) (eq : ∀ i, d i - e i = n i * u)
      (z : K) (hz : ‖z‖ = Real.exp u) :=
    W.roots_zero.step bdd he (y := y) (v := delta (W.digit y) n z) (by
      intro i
      rw [Pi.zero_apply, sub_zero, delta, mul_sub, mul_one, add_sub_cancel]
      rw [← W.r_eq (eq i)]
      exact monomial i (hy.2 i) hz _)
  have test := hw y hy.1 (ann ht) _ (safe hd hy.2 ht hr) _
    (fun _ => P.value p W.x (d + Line t n))
    (step _ t hr.2.1 (by simp [Line]))
    (fun _ z hz => step _ (-t) hr.1 (by simp [Line]) z (by simpa [ann] using hz))
  simp only [Fintype.sum_unique, Fintype.card_unit, Nat.cast_one] at test
  linarith

private def lift (d : α → ℝ) (s : ℝ) (i : α) := d i + s

private lemma tlift (d : α → ℝ) (a : ℝ) : Tendsto (fun t => lift d (a*t)) (𝓝[>] 0) (𝓝 d) := by
  have h : Continuous fun t => lift d (a*t) :=
    continuous_pi fun _ => continuous_const.add (continuous_const.mul continuous_id)
  have e : lift d (a*0) = d := by ext; simp [lift]
  simpa only [e] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

variable [Fintype α] [IsAlgClosed K]

private lemma diagonal (hw : W.Compared p) (bdd : BddBelow (range p)) (hd : d ∈ W.band) :
    let f := P.value p W.x
    ∃ᶠ t in 𝓝[>] (0:ℝ), f (lift d t) + f (lift d (-3*t)) ≤ 2 * f (lift d (-1*t)) := by
  have hm (a) : ∀ᶠ t in 𝓝[>] (0:ℝ), lift d (a*t) ∈ W.band :=
    tlift d a (W.open_band.mem_nhds hd)
  refine ((small K).and_eventually ((hm (-1)).and ((hm 1).and
    ((hm (-3)).and ((hm 3).and (hm (-5))))))).mono ?_
  rintro t ⟨ht, h0, hp, hn, hpp, hnn⟩
  have ep : lift d (-1*t) + Line t (fun _ => 2) = lift d t := by
    ext; simp [Line, lift]; ring
  have en : lift d (-1*t) - Line t (fun _ => 2) = lift d (-3*t) := by
    ext; simp [Line, lift]; ring
  have epp : lift d (-1*t) + (2:ℝ) • Line t (fun _ => 2) = lift d (3*t) := by
    ext; simp [Line, lift]; ring
  have enn : lift d (-1*t) - (2:ℝ) • Line t (fun _ => 2) = lift d (-5*t) := by
    ext; simp [Line, lift]; ring
  rw [← ep, ← en]
  exact radial hw bdd h0 ht ⟨by simpa only [ep, one_mul] using hp, en.symm ▸ hn,
    epp.symm ▸ hpp, enn.symm ▸ hnn⟩

lemma value_cont (hp : P.Regular K p) {x : X} (hd : d ∈ P.D) :
    ContinuousAt (P.value p x) d := by
  obtain ⟨W, rfl, hd', hw⟩ := hp.cover x hd
  let f := P.value p W.x
  have mono : MonotoneOn f P.D := P.value_mono hp.bdd W.x
  have mem := P.open_D.mem_nhds hd
  have hm (a) : ∀ᶠ t in 𝓝[>] (0:ℝ), lift d (a*t) ∈ P.D := tlift d a mem
  let S := {y | ∃ s, s < 0 ∧ lift d s ∈ P.D ∧ y = f (lift d s)}
  have nonempty : S.Nonempty := by
    obtain ⟨t, ht, h⟩ := (eventually_mem_nhdsWithin.and (hm (-1))).exists
    exact ⟨_, _, mul_neg_of_neg_of_pos (by norm_num) ht, h, rfl⟩
  have bdd : BddAbove S := by
    use f d
    rintro _ ⟨s, hs, h, rfl⟩
    exact mono h hd (fun _ => add_le_of_nonpos_right hs.le)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨s, hs, m, rfl⟩, hit⟩ := exists_lt_of_lt_csSup nonempty
    (sub_lt_self _ (half_pos hε))
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 ((-s)/3) :=
    Ioo_mem_nhdsGT (by linarith)
  obtain ⟨t, h, ⟨ht, hst⟩, hn, hp', hz⟩ := ((diagonal hw hp.bdd hd').and_eventually
    (he.and ((hm (-3)).and ((hm 1).and (hm (-1)))))).exists
  rw [one_mul] at hp'
  have low := mono m hn (fun _ => add_le_add le_rfl (by linarith))
  have high : f (lift d (-1*t)) ≤ sSup S :=
    le_csSup bdd ⟨_, by linarith, hz, rfl⟩
  change f (lift d t) + f _ ≤ 2 * f _ at h
  have squeeze : ∀ᶠ z in 𝓝 d, f (lift d s) ≤ f z ∧ f z ≤ f (lift d t) := by
    have : ∀ᶠ z in 𝓝 d, ∀ i, z i ∈ Ioo (lift d s i) (lift d t i) :=
      eventually_all.mpr fun i => (continuous_apply i).continuousAt
        (Ioo_mem_nhds ((add_lt_iff_neg_left _).mpr hs) (lt_add_of_pos_right _ ht))
    filter_upwards [mem, this] with z hz' hz''
    exact ⟨mono m hz' (fun i => (hz'' i).1.le), mono hz' hp' (fun i => (hz'' i).2.le)⟩
  filter_upwards [squeeze] with z hzz
  change dist (f z) (f d) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [squeeze.self_of_nhds]

lemma midpoint (hp : P.Regular K p) (hw : W.Compared p) (hd : d ∈ W.band)
    {v} (hv : v ∈ Room W d) :
    P.value p W.x (d + v) + P.value p W.x (d - v) ≤ 2 * P.value p W.x d := by
  let L (t : ℝ) := Line t (fun i => ⌊v i / t⌋)
  have h : Tendsto L (𝓝[>] 0) (𝓝 v) := by
    rw [tendsto_pi_nhds]
    intro i
    have : Tendsto (fun t => v i - t) (𝓝[>] 0) (𝓝 (v i)) := by
      have hsub : Tendsto (fun t => v i - t) (𝓝[>] 0) (𝓝 (v i - 0)) :=
        tendsto_const_nhds.sub nhdsWithin_le_nhds
      simpa using hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' this tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      unfold L Line
      linarith [(div_lt_iff₀ ht).mp (Int.lt_floor_add_one (v i / t))]
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (le_div_iff₀ ht).mp (Int.floor_le _)
  have c := (value_cont hp (x := W.x) (W.band_subset hv.1)).tendsto.comp
    (tendsto_const_nhds.add h)
  have c' := (value_cont hp (x := W.x) (W.band_subset hv.2.1)).tendsto.comp
    (tendsto_const_nhds.sub h)
  have he : ∀ᶠ t in 𝓝[>] 0, L t ∈ Room W d := h (room_open.mem_nhds hv)
  exact le_of_tendsto_of_frequently (c.add c') <| ((small K).and_eventually he).mono
    fun _ ht => radial hw hp.bdd hd ht.1 ht.2

lemma concave (hp : P.Regular K p) (x : X) : ConcaveOn ℝ P.D (P.value p x) := by
  refine tent P.convex_D (fun _ hd => (value_cont hp hd).continuousWithinAt) ?_
  intro d hd v
  obtain ⟨W, rfl, hd', hw⟩ := hp.cover x hd
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 ((0:ℝ) • v)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds |>.smul tendsto_const_nhds
  rw [zero_smul] at ht
  have : ∀ᶠ t : ℝ in 𝓝[>] 0, t • v ∈ Room W d :=
    ht (room_open.mem_nhds (room_zero hd'))
  exact this.frequently.mono fun _ => midpoint hp hw hd'

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
