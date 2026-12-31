module

public import OAI.ArithmeticGeometry.Langlands.Adic.GaussDepth
public import OAI.ArithmeticGeometry.Langlands.FF.Witt
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Ainf.Gauss
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WGauss

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal

open ArithmeticGeometry.Langlands

open FF B Adic

variable [Theory] {p : ℕ} [Fact p.Prime]

abbrev RingB (p : ℕ) [Fact p.Prime] := Bt p (Cp p) .allPlus

section
omit [Theory]
def rad (h : ℕ) : ℝ := h + 1
def precision (h : ℕ) : ℝ := 2 * h + 1
lemma rad_one (h : ℕ) : 1 ≤ rad h := by simp [rad]
lemma rad_mem (h : ℕ) : rad h ∈ Region.allPlus := zero_lt_one.trans_le (rad_one _)

private theorem one_mem : (1 : ℝ) ∈ Region.allPlus := (zero_lt_one : (0 : ℝ) < 1)
end

lemma rise {s t d : ℝ} {x : RingB p} (h : High s x d) (hs : 0 < s) (ht : s ≤ t) :
    High t x d :=
  h.rising trivial hs (hs.trans_le ht) ht

/-- For later: a condition on periods to ensure low depth on desired range. -/
def Thin (x : RingB p) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, pRad p (c * ((n : ℝ) + 1)) ≤ gauss ((p : ℝ) ^ n) x

variable [WittData]

abbrev tunnel : AinfC p →+* RingB p := ofWitt ..

/-- Accuracy also at radii other than rad h, to deduce thinness. -/
def Draft (h : ℕ) (x : RingB p) (a : AinfC p) : Prop :=
  ∀ s : ℝ, 1 ≤ s → High s (tunnel a - x) (min (precision h) (2 * s - 1))

variable {h : ℕ} {x : RingB p} {a : AinfC p}

lemma Draft.high (ha : Draft h x a) :
    High (rad h) (tunnel a - x) (precision h) :=
  (ha _ (rad_one h)).mono (le_min le_rfl (by unfold precision rad; linarith))


open Filter Topology

omit [WittData] in
private lemma near (x : RingB p) (d : ℝ) :
    {y | High 1 (y - x) d} ∈ 𝓝 x :=
  ((continuous_gauss 1).comp (continuous_id.sub continuous_const)).continuousAt
    (ge_mem_nhds (by simp [pRad_pos]))

omit [WittData] in
private lemma negative {i : ℤ} (hi : i < 0) {y : unitBall (Tilt p (Cp p))}
    (hy : (p : ℝ) ^ (-i) * ‖y‖^ (1 : ℝ) ≤ pRad p 1) {s : ℝ} (hs : 1 ≤ s) :
    High s ((p : ℚ_[p]) ^ i • teich p .allPlus y.val) (2 * s - 1) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' : (p : ℝ) ^ (-i) = pRad p i := by rw [pRad, ← Real.rpow_intCast, Int.cast_neg]
  have hz : ‖y‖ ≤ pRad p (1 - i) := by
    apply le_of_mul_le_mul_left _ (pRad_pos p i)
    rw [hp', Real.rpow_one] at hy
    rwa [← pRad_add, add_sub_cancel]
  have hs' : 0 < s := zero_lt_one.trans_le hs
  rw [High, gauss_smul, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg, hp',
    gauss_teich hs' y.val (fun _ => y.2)]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz hs'.le)
    (pRad_nonneg ..)).trans ?_
  rw [← pRad_mul, ← pRad_add, pRad_le_pRad]
  have : (i : ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
  nlinarith


lemma exists_draft (hx : High 1 x 1) (h : ℕ) : ∃ a, Draft h x a := by
  obtain ⟨_, hy, y, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_ofLaurent trivial x) _
    (near x (precision h))
  change High _ _ _ at hy
  have hy' := (hy.mono (show 1 ≤ precision h by unfold precision; simp)).add hx
  rw [sub_add_cancel, High, gauss_ofLaurent_le_iff one_mem] at hy'
  obtain ⟨t, ht⟩ := ((hasSum_ofLaurent y).eventually (near (ofLaurent p _ .allPlus y)
    (precision h))).exists
  change High _ _ _ at ht
  let f (i : ℤ) : AinfC p :=
    if i < 0 then 0 else p ^ i.toNat * WittVector.teichmuller p (y.digit i)
  refine ⟨∑ i ∈ t, f i, fun s hs => High.trans ?_ ((rise (ht.trans hy)
    zero_lt_one hs).mono (min_le_left ..))⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine high_sum fun i _ => ?_
  dsimp only [f]
  split_ifs with hi
  · rw [map_zero, zero_sub]
    exact ((negative hi (hy' i) hs).mono (min_le_right ..)).neg
  rw [tunnel, map_mul, map_pow, map_natCast, ofWitt_teichmuller,
    ← Int.toNat_of_nonneg (not_lt.mp hi), zpow_natCast, Algebra.smul_def,
    map_pow, map_natCast, Int.toNat_natCast, sub_self]
  exact high_zero


lemma gauss_tunnel {s : ℝ} (hs : 0 < s) (a : AinfC p) :
    gauss s (tunnel a) = Ainf.gauss s a :=
  gauss_ofLaurent hs _

lemma Thin.low (hx : Thin x) :
    ∃ k : ℕ, ∀ (K : ℕ) (_ : k ≤ K) (h : ℕ) (a : AinfC p), Draft h x a →
      ∀ n : ℕ, K * (n + 1) ≤ h → Ainf.Low ((p : ℝ) ^ n) a (K * ((n : ℝ) + 1)) := by
  obtain ⟨c, hc⟩ := hx
  refine ⟨c * (c + c + 1), fun K hK h a ha n hn => ?_⟩
  let m := c + (c + n)
  have hK' : (c : ℝ) * ((m : ℝ) + 1) ≤ K * ((n : ℝ) + 1) := by
    have : c * (m + 1) ≤ K * (n + 1) := calc
      _ ≤ c * ((c + c + 1) * (n + 1)) := Nat.mul_le_mul_left _ (by dsimp [m]; nlinarith)
      _ ≤ _ := by rw [← mul_assoc]; gcongr
    exact_mod_cast this
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hs := one_le_pow₀ hp.le (n := m)
  have H : (c : ℝ) * ((m : ℝ) + 1) < min (precision h) (2 * (p : ℝ) ^ m - 1) := by
    refine lt_min (hK'.trans_lt ?_) ?_
    · have : (K : ℝ) * ((n : ℝ) + 1) ≤ (h : ℝ) := by exact_mod_cast hn
      unfold precision
      linarith
    · have hpw (i : ℕ) : (i : ℝ) + 1 ≤ (p : ℝ) ^ i := by
        exact_mod_cast (Nat.lt_two_pow_self (n := i)).trans_le
          (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
      have hb := mul_le_mul (hpw c) (hpw (c + n)) (by positivity) (by positivity)
      rw [← pow_add] at hb
      dsimp [m]
      push_cast at hb ⊢
      nlinarith
  refine (pRad_le_pRad.mpr hK').trans (le_trans (hc m) ?_)
  refine le_trans ?_ (Ainf.gauss_antitone (pow_pos (zero_lt_one.trans hp) _)
    (pow_le_pow_right₀ hp.le (show n ≤ m by omega)) a)
  have hh := gauss_sub ((p : ℝ) ^ m) (tunnel a) (tunnel a - x)
  rw [sub_sub_cancel, gauss_tunnel (zero_lt_one.trans_le hs)] at hh
  exact (le_max_iff.mp hh).resolve_right
    (not_le.mpr (((ha _ hs).le.trans_lt (pRad_strictAnti p H)).trans_le (hc m)))

lemma detect (ha : High (rad h) (tunnel a) (precision h)) :
    ∃ b c, a = WittVector.teichmuller p (Tilt.pFlat p) * b + p ^ h * c := by
  rcases h.eq_zero_or_pos with rfl|hp
  · exact ⟨0, a, by simp⟩
  have hs := zero_lt_one.trans_le (rad_one h)
  rw [High, gauss_tunnel hs] at ha
  obtain ⟨z, hz, b, c, he⟩ := WGauss.nil_rect hs ha hp (e := 1)
    (by unfold precision rad; linarith)
  unfold Deep at hz
  rw [pRad_one, ← Tilt.norm_pFlat] at hz
  obtain ⟨d, hd⟩ := map_dvd (WGauss.teich p) (WGauss.dvd_ball hz)
  exact ⟨d * b, c, by rw [he, hd, mul_assoc]⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal
