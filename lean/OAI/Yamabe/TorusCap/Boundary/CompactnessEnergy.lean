module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace OAI

/-!
# A rapid decay bootstrap on a collar

The ODE on each mode is encoded by `ModeSystem`. We use a boundary
flux sign and a pair of scalar energies on hard modes (`collar_energy`),
plus a Volterra equation for longitudinal modes. With a tame estimate
for the forcing at truncated weights we obtain `rapid_decay`.
-/

public section

namespace Yamabe.TorusCap.Boundary.Compactness

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem slope_bd {s : Set ℝ} (hs : Convex ℝ s)
    (f : ℝ → ℝ) (C : ℝ)
    (h : ∀ x ∈ s, ∃ m ≤ C, HasDerivWithinAt f m s x)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hle : x ≤ y) :
    f y - f x ≤ C * (y - x) := by
  refine hs.image_sub_le_mul_sub_of_deriv_le ?_ ?_ ?_ _ hx _ hy hle
  · intro z hz
    obtain ⟨_, _, hD⟩ := h z hz
    exact hD.continuousWithinAt
  · intro z hz
    obtain ⟨_, _, hD⟩ := h z (interior_subset hz)
    exact hD.differentiableWithinAt.mono interior_subset
  · intro z hz
    obtain ⟨_, hle', hD⟩ := h z (interior_subset hz)
    exact ((hD.hasDerivAt (mem_interior_iff_mem_nhds.mp hz)).deriv).le.trans hle'

/-- Energy estimate with cutoff already incorporated (terminal value zero).
Both energies have upper bounds on their derivatives from expanding
`‖u' + Bu‖²` and estimating mixed terms. Control one energy from
the initial end, the other from the terminal end. -/
private theorem terminal_energy
    (B : E →L[ℝ] E) (hsym : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    {K : ℝ} (hK : ‖B‖ ≤ K)
    (u : ℝ → E) (hflux : ⟪B (u 0), u 0⟫ ≤ 0)
    {b C : ℝ} (hb : 0 ≤ b) (hend : u b = 0)
    (hu : ∀ s ∈ Icc 0 b, ∃ d, HasDerivWithinAt u d (Icc 0 b) s ∧
                            ‖d + B (u s)‖ ≤ C)
    {x : ℝ} (hx : x ∈ Icc 0 b) :
    ‖B (u x)‖ ^ 2 ≤ K * C ^ 2 * b := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  let F s := ⟪B (u s), u s⟫
  let G s := K * F s - ‖B (u s)‖ ^ 2
  have both (s) (hs : s ∈ Icc 0 b) :
      (∃ m ≤ C ^ 2, HasDerivWithinAt F m (Icc 0 b) s) ∧
      (∃ m ≤ K * C ^ 2, HasDerivWithinAt G m (Icc 0 b) s) := by
    obtain ⟨d, hu', h⟩ := hu s hs
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_add_sq_real] at hsq
    have hd : HasDerivWithinAt (fun s => B (u s)) (B d) (Icc 0 b) s :=
      B.hasFDerivAt.comp_hasDerivWithinAt s hu'
    have hF : HasDerivWithinAt F (2 * ⟪d, B (u s)⟫) (Icc 0 b) s := by
      have hf := hd.inner ℝ hu'
      rw [hsym d, real_inner_comm d] at hf
      simpa [two_mul] using hf
    constructor
    · refine ⟨_, ?_, hF⟩
      linarith only [hsq, sq_nonneg ‖d‖, sq_nonneg ‖B (u s)‖]
    · refine ⟨_, ?_, (hF.const_mul K).sub hd.norm_sq⟩
      have hcross : -⟪B (u s), B d⟫ ≤ K * (‖B (u s)‖ * ‖d‖) := by
        calc _ ≤ ‖B (u s)‖ * ‖B d‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
             _ ≤ ‖B (u s)‖ * (K * ‖d‖) := by
               exact mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hK _) (norm_nonneg _)
             _ = _ := by ring
      linarith only [hcross, mul_le_mul_of_nonneg_left hsq hK0,
        mul_nonneg hK0 (sq_nonneg (‖B (u s)‖ - ‖d‖))]
  have hFx := slope_bd (convex_Icc 0 b) F _ (fun s hs => (both s hs).1)
    (left_mem_Icc.mpr hb) hx hx.1
  have hGx := slope_bd (convex_Icc 0 b) G _ (fun s hs => (both s hs).2)
    hx (right_mem_Icc.mpr hb) hx.2
  have hGb : G b = 0 := by simp [G, F, hend]
  rw [hGb] at hGx
  change _ - (K * F x - _) ≤ _ at hGx
  change F 0 ≤ 0 at hflux
  linarith only [mul_le_mul_of_nonneg_left hFx hK0, hGx, mul_nonpos_of_nonneg_of_nonpos hK0 hflux]

/-- One-frequency collar energy estimate. We gain 1/2 derivative pointwise. -/
private theorem collar_energy
    (B : E →L[ℝ] E) (hsym : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    {K : ℝ} (hK : ‖B‖ ≤ K)
    (u : ℝ → E) (hflux : ⟪B (u 0), u 0⟫ ≤ 0)
    {a b C : ℝ} (hab : a < b) (hb : b ≤ 1)
    (hu0 : ∀ s ∈ Icc 0 b, ‖u s‖ ≤ C)
    (hu : ∀ s ∈ Icc 0 b, ∃ d, HasDerivWithinAt u d (Icc 0 b) s ∧
                            ‖d + B (u s)‖ ≤ C)
    {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖B (u x)‖ ≤ (2 / (b - a)) * √K * C := by
  have hx' : x ∈ Icc 0 b := ⟨hx.1, hx.2.trans hab.le⟩
  have hb0 := hx'.1.trans hx'.2
  have hc0 := (norm_nonneg _).trans (hu0 x hx')
  have hk0 := (norm_nonneg _).trans hK
  let v (t : ℝ) := (b - t) • u t
  have hflux' : ⟪B (v 0), v 0⟫ ≤ 0 := by
    simp only [v, sub_zero, map_smul, real_inner_smul_left, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hb0 <| mul_nonpos_of_nonneg_of_nonpos hb0 hflux
  have hen : ‖B (v x)‖ ^ 2 ≤ K * (2 * C) ^ 2 * b := by
    refine terminal_energy B hsym hK v hflux' hb0 (by simp [v]) ?_ hx'
    intro s hs
    obtain ⟨d, hu', hd⟩ := hu s hs
    refine ⟨_, ((hasDerivWithinAt_id s _).const_sub b).smul hu', ?_⟩
    simp only [v, map_smul, id_eq, neg_smul, one_smul]
    rw [add_right_comm, ← smul_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr hs.2), two_mul]
    have hb' : b - s ≤ 1 := by linarith only [hb, hs.1]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hb').trans hd) (hu0 s hs)
  have hn : ‖B (v x)‖ ≤ 2 * √K * C := by
    apply le_of_sq_le_sq _ (by positivity)
    refine hen.trans ?_
    rw [mul_pow _ _ (2 : ℕ), mul_pow (2 * √K), mul_pow (2 : ℝ) (√K), Real.sq_sqrt hk0]
    calc
      _ ≤ K * (2 ^ 2 * C ^ 2) := mul_le_of_le_one_right (by positivity) hb
      _ = _ := by ring
  simp only [v, map_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hx'.2)] at hn
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hab)]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hx.2 b) (norm_nonneg _)).trans hn

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem volterra
    {v f : ℝ → F} {a c L : ℝ} (hc : 0 ≤ c) (hl : 0 < L)
    (hv : v 0 = 0)
    (hd : ∀ s ∈ Icc 0 a, HasDerivWithinAt v (f s) (Icc 0 a) s)
    (hf : ∀ s ∈ Icc 0 a, ‖f s‖ ≤ c * Real.exp (L * s))
    {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖v x‖ ≤ c / L * Real.exp (L * x) := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := v) (f' := f)
    (B := fun s => c / L * Real.exp (L * s))
    (B' := fun s => c * Real.exp (L * s))
    ?_ ?_ ?_ ?_ ?_ hx
  · exact fun s hs => (hd s hs).continuousWithinAt
  · intro s hs
    refine (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (Icc_mem_nhdsGE hs.2)
      (Icc_subset_Icc_left hs.1)
  · rw [hv, norm_zero]
    positivity
  · intro s
    convert! ((hasDerivAt_id' s).const_mul L).exp.const_mul (c / L) using 1
    field_simp
  · exact fun s hs => hf s (Ico_subset_Icc_self hs)

/-- Properties of one collar mode block. -/
structure HalfSystem (B : E →L[ℝ] E) (D : E →L[ℝ] F)
    (u f : ℝ → E) (K w len : ℝ) : Prop where
  Kpos : 0 ≤ K
  weight_ge_one : 1 ≤ w
  coulomb : D (u 0) = 0
  ode : ∀ t ∈ Ico 0 len, HasDerivWithinAt u (f t - B (u t)) (Ico 0 len) t
  symmetry : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫
  div_curl : ∀ x, D (B x) = 0
  upper : ‖B‖ ≤ K * w
  div_upper : ‖D‖ ≤ K * w
  lower : ∀ x, w * ‖x‖ ≤ K * (‖B x‖ + ‖D x‖ + ‖x‖)

private structure ModeSystem (B : E →L[ℝ] E) (D : E →L[ℝ] F)
    (u f : ℝ → E) (K w len : ℝ) : Prop extends HalfSystem B D u f K w len where
  flux : ⟪B (u 0), u 0⟫ ≤ 0

variable {B : E →L[ℝ] E} {D : E →L[ℝ] F}
    {u f : ℝ → E} {K w len : ℝ}

private theorem ModeSystem.hard
    (sys : ModeSystem B D u f K w len)
    {a b δ : ℝ} (hab : a < b) (hb : b < len) (hlen : len ≤ 1)
    (hu : ∀ t ∈ Icc 0 b, ‖u t‖ ≤ δ)
    (hf : ∀ t ∈ Icc 0 b, ‖f t‖ ≤ δ)
    {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖B (u x)‖ ≤ (2 / (b - a)) * √(K * w) * δ := by
  refine collar_energy B sys.symmetry sys.upper u sys.flux hab
    (hb.le.trans hlen) hu ?_ hx
  have hsub : Icc 0 b ⊆ Ico 0 len := fun t ht => ⟨ht.1, ht.2.trans_lt hb⟩
  intro t ht
  refine ⟨_, (sys.ode t (hsub ht)).mono hsub, ?_⟩
  simpa using hf t ht

private theorem ModeSystem.longitudinal
    (sys : ModeSystem B D u f K w len)
    {a c L : ℝ} (ha : a < len)
    (hc : 0 ≤ c) (hl : 0 < L)
    (hf : ∀ t ∈ Icc 0 a, ‖f t‖ ≤ c * Real.exp (L * t))
    {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖D (u x)‖ ≤ K * w * c / L * Real.exp (L * x) := by
  have hsub : Icc 0 a ⊆ Ico 0 len := fun t ht => ⟨ht.1, ht.2.trans_lt ha⟩
  have hK := sys.Kpos
  have hw : 0 < w := zero_lt_one.trans_le sys.weight_ge_one
  refine volterra (v := fun t => D (u t)) (f := fun t => D (f t))
    (by positivity) hl sys.coulomb ?_ ?_ hx
  · intro t ht
    have h := D.hasFDerivAt.comp_hasDerivWithinAt t ((sys.ode t (hsub ht)).mono hsub)
    simpa [sys.div_curl, Function.comp_def] using h
  · intro t ht
    rw [mul_assoc (K * w) c]
    exact (D.le_of_opNorm_le sys.div_upper _).trans
      (mul_le_mul_of_nonneg_left (hf t ht) (by positivity))

/-- Weighted estimate improving decay by combining the hard-mode
energy estimate and the Volterra estimate using ellipticity. -/
private theorem ModeSystem.refine_decay
    (sys : ModeSystem B D u f K w len)
    {a b c M L W : ℝ}
    (hab : a < b) (hb : b < len) (hlen : len ≤ 1)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hL : 0 < L) (hW : 0 < W)
    (hu : ∀ t ∈ Icc 0 b, W * ‖u t‖ ≤ c * √w)
    (hf : ∀ t ∈ Icc 0 b, W * ‖f t‖ ≤ c * √w)
    (hf2 : ∀ t ∈ Icc 0 a, W * ‖f t‖ ≤ M * Real.exp (L * t))
    {x : ℝ} (hx : x ∈ Icc 0 a) :
    W * ‖u x‖ ≤
      (K * (2 / (b - a) * √K * c + c) + K ^ 2 * M / L) * Real.exp (L * x) := by
  have hw1 := sys.weight_ge_one
  have hw : 0 < w := zero_lt_one.trans_le hw1
  have hK := sys.Kpos
  have hb0 := sub_pos.mpr hab
  let δ := c * √w / W
  have U : ∀ t ∈ Icc 0 b, ‖u t‖ ≤ δ :=
    fun t ht => (le_div_iff₀' hW).2 (hu t ht)
  have F : ∀ t ∈ Icc 0 b, ‖f t‖ ≤ δ :=
    fun t ht => (le_div_iff₀' hW).2 (hf t ht)
  have G : ∀ t ∈ Icc 0 a, ‖f t‖ ≤ (M / W) * Real.exp (L * t) := by
    intro t ht
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hW).2 (hf2 t ht)
  have hard := sys.hard hab hb hlen U F hx
  have hard' : ‖B (u x)‖ ≤ (w / W) * (2 / (b - a) * √K * c) := by
    refine hard.trans (le_of_eq ?_)
    rw [Real.sqrt_mul hK]
    unfold δ
    calc
      _ = (√w) ^ 2 / W * (2 / (b - a) * √K * c) := by ring
      _ = _ := by rw [Real.sq_sqrt hw.le]
  have soft := sys.longitudinal (hab.trans hb) (by positivity) hL G hx
  have raw : ‖u x‖ ≤ (w / W) * c := by
    refine (U x ⟨hx.1, hx.2.trans hab.le⟩).trans ?_
    unfold δ
    rw [mul_comm _ c, ← mul_div_assoc]
    have hs : √w ≤ w := by nlinarith only [hw1, Real.sq_sqrt hw.le]
    gcongr
  let A := K * (2 / (b - a) * √K * c + c)
  let Y := K ^ 2 * M / L
  have hraw : w * ‖u x‖ ≤ w / W * (A + Y * Real.exp (L * x)) := by
    refine (sys.lower (u x)).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hard' soft) raw) hK).trans ?_
    unfold A Y
    exact le_of_eq (by ring)
  rw [div_mul_eq_mul_div, le_div_iff₀' hW, mul_left_comm W w] at hraw
  refine (le_of_mul_le_mul_left hraw hw).trans ?_
  have e : 1 ≤ Real.exp (L * x) := Real.one_le_exp (mul_nonneg hL.le hx.1)
  change A + _ ≤ (A + Y) * _
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (by unfold A; positivity) e) le_rfl

/-- Elementary self-improvement abstracted out of the exponentially
weighted sup norm estimate. -/
private theorem bootstrap
    (p : ℝ → Prop)
    (init : ∃ M, 0 ≤ M ∧ p M)
    (up : ∀ M M', M ≤ M' → p M → p M')
    (A : ℝ) (hA : 0 < A)
    (step : ∀ M, 0 ≤ M → p M → p (A + M / 2)) :
    p (3 * A) := by
  let s := {M | 0 ≤ M ∧ p M}
  have hb : BddBelow s := ⟨0, fun M h => h.1⟩
  have hn : s.Nonempty := init
  obtain ⟨M, hM, hsmall⟩ :=
    exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf s) (show 0 < A / 2 by positivity))
  have hM0 := hM.1
  have hstep : A + M / 2 ∈ s := ⟨by positivity, step M hM0 hM.2⟩
  have h := csInf_le hb hstep
  exact up M _ (by linarith) hM.2

/-- Uniform decay on a closed time interval. -/
@[expose] def Decay {ι : Type*} {V : Type*} [Norm V]
    (w : ι → ℝ) (u : ι → ℝ → V) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t ∈ Icc 0 a, w i * ‖u i t‖ ≤ C

/-- Gain half a derivative on any shorter collar given a weighted tame estimate. -/
private theorem gain_half
    {ι : Type*} {w old new : ι → ℝ} {u f : ι → ℝ → E}
    {B : ι → E →L[ℝ] E} {D : ι → E →L[ℝ] F}
    (hlen : len ≤ 1)
    (sys : ∀ i, ModeSystem (B i) (D i) (u i) (f i) K (w i) len)
    (hold : ∀ i, 1 ≤ old i)
    (hnew : ∀ i, 0 < new i)
    (hstep : ∀ i, new i ≤ old i * √(w i))
    {a b : ℝ} (hab : a < b) (hb : b < len)
    (hu : Decay old u b) (hf : Decay old f b)
    (tame : ∃ T : ℝ, 0 < T ∧ ∀ (N : ℝ), 0 < N →
      ∀ t ∈ Icc 0 a, ∀ M : ℝ, 0 ≤ M →
      (∀ i, min N (new i) * ‖u i t‖ ≤ M) →
      (∀ i, min N (new i) * ‖f i t‖ ≤ T * M)) :
    Decay new u a := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, by norm_num, fun i => isEmptyElim i⟩
  have hK : 0 ≤ K := (sys (Classical.ofNonempty)).Kpos
  obtain ⟨C, hC, hu⟩ := hu
  obtain ⟨C', hC', hf⟩ := hf
  obtain ⟨T, hT, ht⟩ := tame
  let c := max C C'
  let L := 2 * K ^ 2 * T + 1
  let A := K * (2 / (b - a) * √K * c + c) + 1
  have hb0 := sub_pos.mpr hab
  have hc : 0 < c := lt_of_lt_of_le hC (le_max_left _ _)
  have hL : 0 < L := by unfold L; positivity
  have hA : 0 < A := by unfold A; positivity
  have main (N : ℝ) (hN : 0 < N) :
      ∀ i, ∀ t ∈ Icc 0 a, min N (new i) * ‖u i t‖ ≤ (3 * A) * Real.exp (L * t) := by
    let W i := min N (new i)
    let p (M : ℝ) := ∀ i, ∀ t ∈ Icc 0 a,
      W i * ‖u i t‖ ≤ M * Real.exp (L * t)
    have hW (i) : 0 < W i := lt_min hN (hnew i)
    have pass (i) (z : ℝ) (hz : 0 ≤ z) (h : old i * z ≤ c) :
        W i * z ≤ c * √(w i) := by
      calc
        _ ≤ (old i * √(w i)) * z :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (hstep _)) hz
        _ = old i * z * √(w i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
    refine bootstrap p ?_ ?_ A hA ?_
    · refine ⟨N * C, by positivity, ?_⟩
      intro i t ht
      have h0 : ‖u i t‖ ≤ C :=
        (le_mul_of_one_le_left (norm_nonneg _) (hold i)).trans
          (hu i t ⟨ht.1, ht.2.trans hab.le⟩)
      exact (mul_le_mul (min_le_left _ _) h0 (norm_nonneg _) hN.le).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hL.le ht.1)))
    · intro M M' h hM i t ht
      exact (hM i t ht).trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    · intro M hM h i t htt
      have hh : ∀ s ∈ Icc 0 a, W i * ‖f i s‖ ≤ (T * M) * Real.exp (L * s) := by
        intro s hs
        rw [mul_assoc]
        exact ht N hN s hs _ (by positivity) (fun j => h j s hs) i
      refine ((sys i).refine_decay hab hb hlen hc.le (by positivity) hL (hW i)
        (fun s hs => pass i _ (norm_nonneg _) ((hu i s hs).trans (le_max_left _ _)))
        (fun s hs => pass i _ (norm_nonneg _) ((hf i s hs).trans (le_max_right _ _)))
        hh htt).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      refine add_le_add (by unfold A; linarith only) ?_
      rw [div_le_iff₀ hL]
      unfold L
      linarith only [hM]
  refine ⟨(3 * A) * Real.exp (L * a), by positivity, ?_⟩
  intro i t ht
  have hi := main (new i) (hnew i) i t ht
  rw [min_self] at hi
  refine hi.trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL.le)) (by positivity)

/-- Gain all derivatives on shorter collars. -/
private theorem rapid_decay
    {ι : Type*} {w : ι → ℝ} {u f : ι → ℝ → E}
    {B : ι → E →L[ℝ] E} {D : ι → E →L[ℝ] F}
    (hlen : len ≤ 1)
    (sys : ∀ i, ModeSystem (B i) (D i) (u i) (f i) K (w i) len)
    (base : ∀ a < len, Decay (fun _ => 1) u a)
    (tame : ∀ s : ℝ, 0 ≤ s → ∀ a < len, ∃ T : ℝ, 0 < T ∧ ∀ (N : ℝ), 0 < N →
      ∀ t ∈ Icc 0 a, ∀ M : ℝ, 0 ≤ M →
      (∀ i, min N (w i ^ s) * ‖u i t‖ ≤ M) →
      (∀ i, min N (w i ^ s) * ‖f i t‖ ≤ T * M))
    (s : ℝ) (a : ℝ) (ha : a < len) :
    Decay (fun i => w i ^ s) u a := by
  have hw i := (sys i).weight_ge_one
  have hp i : 0 < w i := zero_lt_one.trans_le (hw i)
  have tame_full (p : ℝ) (hp0 : 0 ≤ p) (b : ℝ) (hb : b < len)
      (hu : Decay (fun i => w i ^ p) u b) :
      Decay (fun i => w i ^ p) f b := by
    obtain ⟨T, hT, htame⟩ := tame p hp0 b hb
    obtain ⟨C, hC, hu⟩ := hu
    refine ⟨T * C, by positivity, ?_⟩
    intro i t ht
    have hf := htame (w i ^ p) (Real.rpow_pos_of_pos (hp i) p) t ht C hC.le
      (fun j => (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
        (hu j t ht)) i
    rwa [min_self] at hf
  have all (n : ℕ) : ∀ x < len, Decay (fun i => w i ^ ((n : ℝ) / 2)) u x := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      intro x hx
      obtain ⟨b, hxb, hb⟩ := exists_between hx
      refine gain_half hlen sys ?_ ?_ ?_ hxb hb (ih b hb)
        (tame_full _ (by positivity) b hb (ih b hb))
        (tame _ (by positivity) x hx)
      · exact fun i => Real.one_le_rpow (hw i) (by positivity)
      · exact fun i => Real.rpow_pos_of_pos (hp i) _
      · intro i
        rw [Nat.cast_succ, add_div, Real.rpow_add (hp i), Real.sqrt_eq_rpow]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * s)
  obtain ⟨C, hC, h⟩ := all n a ha
  refine ⟨C, hC, fun i t ht => ?_⟩
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (hw i)
    (show s ≤ (n : ℝ) / 2 by linarith only [hn])) (norm_nonneg _)).trans (h i t ht)

/-! ## Pairing collars -/

open WithLp
noncomputable section

private abbrev Two (V : Type*) := WithLp 2 (V × V)

private theorem norm_two {V : Type*} [NormedAddCommGroup V] (x : Two V) :
    ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [prod_norm_sq_eq_of_L2, add_sq]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

private def twoOp (A A' : E →L[ℝ] F) : Two E →L[ℝ] Two F :=
  (prodContinuousLinearEquiv 2 ℝ F F).symm.toContinuousLinearMap ∘L
    (A.prodMap A') ∘L
    (prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap

private theorem twoOp_upper {A A' : E →L[ℝ] F} {C : ℝ}
    (h : ‖A‖ ≤ C) (h' : ‖A'‖ ≤ C) :
    ‖twoOp A A'‖ ≤ 2 * C := by
  have hc := (norm_nonneg _).trans h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  refine (norm_two _).trans ?_
  rw [two_mul, add_mul]
  change ‖A x.fst‖ + ‖A' x.snd‖ ≤ _
  exact add_le_add
    ((A.le_of_opNorm_le h _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le _ x) hc))
    ((A'.le_of_opNorm_le h' _).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le _ x) hc))

private theorem both_zero {V : Type*} [NormedAddCommGroup V] (x : Two V)
    (hf : x.fst = 0) (hs : x.snd = 0) : x = 0 := by
  exact (WithLp.equiv 2 (V × V)).injective (Prod.ext hf hs)

private theorem HalfSystem.pair
    {B' : E →L[ℝ] E} {D' : E →L[ℝ] F} {u' f' : ℝ → E}
    (h : HalfSystem B D u f K w len)
    (h' : HalfSystem B' D' u' f' K w len)
    (hf : ⟪B (u 0), u 0⟫ + ⟪B' (u' 0), u' 0⟫ ≤ 0) :
    ModeSystem (twoOp B B') (twoOp D D')
      (fun t => toLp 2 (u t, u' t))
      (fun t => toLp 2 (f t, f' t)) (2 * K) w len where
  Kpos := mul_nonneg (by norm_num) h.Kpos
  weight_ge_one := h.weight_ge_one
  flux := hf
  coulomb := both_zero _ h.coulomb h'.coulomb
  ode t ht :=
    (prodContinuousLinearEquiv 2 ℝ E E).symm.hasFDerivAt.comp_hasDerivWithinAt t
      ((h.ode t ht).prodMk (h'.ode t ht))
  symmetry x y := congrArg₂ (· + ·)
    (h.symmetry x.fst y.fst) (h'.symmetry x.snd y.snd)
  div_curl x := both_zero _ (h.div_curl x.fst) (h'.div_curl x.snd)
  upper := by rw [mul_assoc]; exact twoOp_upper h.upper h'.upper
  div_upper := by rw [mul_assoc]; exact twoOp_upper h.div_upper h'.div_upper
  lower x := by
    refine (mul_le_mul_of_nonneg_left (norm_two x) (zero_le_one.trans h.weight_ge_one)).trans ?_
    rw [mul_add, two_mul, add_mul]
    exact add_le_add
      ((h.lower x.fst).trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add
          (norm_fst_le _ (twoOp B B' x))
          (norm_fst_le _ (twoOp D D' x))) (norm_fst_le _ x)) h.Kpos))
      ((h'.lower x.snd).trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add
          (norm_snd_le _ (twoOp B B' x))
          (norm_snd_le _ (twoOp D D' x))) (norm_snd_le _ x)) h.Kpos))

variable {ι : Type*}

/-- Hypotheses for a family of collar mode equations on one side. -/
structure FamilyHalf (w : ι → ℝ)
    (B : ι → E →L[ℝ] E) (D : ι → E →L[ℝ] F)
    (u f : ι → ℝ → E) (K len : ℝ) : Prop where
  system i : HalfSystem (B i) (D i) (u i) (f i) K (w i) len
  base : ∀ a < len, Decay (fun _ => 1) u a
  tame : ∀ s : ℝ, 0 ≤ s → ∀ a < len, ∃ T : ℝ, 0 < T ∧ ∀ (N : ℝ), 0 < N →
    ∀ t ∈ Icc 0 a, ∀ M : ℝ, 0 ≤ M →
    (∀ i, min N (w i ^ s) * ‖u i t‖ ≤ M) →
    (∀ i, min N (w i ^ s) * ‖f i t‖ ≤ T * M)

/-- Two families where only the total boundary flux has the required sign. -/
theorem FamilyHalf.rapid_pair
    {w : ι → ℝ} {u f v g : ι → ℝ → E}
    {B B' : ι → E →L[ℝ] E} {D D' : ι → E →L[ℝ] F}
    (hlen : len ≤ 1)
    (h : FamilyHalf w B D u f K len)
    (h' : FamilyHalf w B' D' v g K len)
    (hf : ∀ i, ⟪B i (u i 0), u i 0⟫ + ⟪B' i (v i 0), v i 0⟫ ≤ 0)
    (s a : ℝ) (ha : a < len) :
    Decay (fun i => w i ^ s) u a ∧ Decay (fun i => w i ^ s) v a := by
  have hw (p : ℝ) (i : ι) : 0 ≤ w i ^ p :=
    Real.rpow_nonneg (zero_le_one.trans (h.system i).weight_ge_one) _
  let both i t : Two E := toLp 2 (u i t, v i t)
  have hb : Decay (fun i => w i ^ s) both a := by
    refine rapid_decay hlen
      (fun i => (h.system i).pair (h'.system i) (hf i)) ?_ ?_ s a ha
    · intro b hb
      obtain ⟨c, hc, hu⟩ := h.base b hb
      obtain ⟨c', hc', hv⟩ := h'.base b hb
      refine ⟨c + c', add_pos hc hc', ?_⟩
      intro i t ht
      refine (mul_le_mul_of_nonneg_left (norm_two (both i t)) zero_le_one).trans ?_
      rw [mul_add]
      exact add_le_add (hu i t ht) (hv i t ht)
    · intro p hp b hb
      obtain ⟨T, hT, hu⟩ := h.tame p hp b hb
      obtain ⟨T', hT', hv⟩ := h'.tame p hp b hb
      refine ⟨T + T', add_pos hT hT', ?_⟩
      intro N hN t ht M hM hbound i
      have hn j : 0 ≤ min N (w j ^ p) := le_min hN.le (hw p j)
      refine (mul_le_mul_of_nonneg_left (norm_two _) (hn i)).trans ?_
      rw [mul_add, add_mul]
      refine add_le_add (hu N hN t ht M hM ?_ i) (hv N hN t ht M hM ?_ i)
      · exact fun j => (mul_le_mul_of_nonneg_left (norm_fst_le _ (both j t)) (hn j)).trans
          (hbound j)
      · exact fun j => (mul_le_mul_of_nonneg_left (norm_snd_le _ (both j t)) (hn j)).trans
          (hbound j)
  obtain ⟨c, hc, hb⟩ := hb
  constructor
  · exact ⟨c, hc, fun i t ht =>
      (mul_le_mul_of_nonneg_left (norm_fst_le _ (both i t)) (hw s i)).trans (hb i t ht)⟩
  · exact ⟨c, hc, fun i t ht =>
      (mul_le_mul_of_nonneg_left (norm_snd_le _ (both i t)) (hw s i)).trans (hb i t ht)⟩

end
end Yamabe.TorusCap.Boundary.Compactness

end

end OAI
