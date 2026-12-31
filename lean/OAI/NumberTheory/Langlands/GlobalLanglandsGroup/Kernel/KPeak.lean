module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KFix
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.NumberTheory.Langlands.FRep.FixedHom
import OAI.NumberTheory.Langlands.FRep.FRepClass
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# Occurrence on compact subgroups

Peaking by powers of a character.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel

open MeasureTheory.Langlands

open URep URep.Class _root_.MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Separation of identity by unitaries. -/
def Separates (K : Type) [Group K] [TopologicalSpace K] : Prop :=
  ∀ g : K, g ≠ 1 → ∃ x : Class K, x.char g ≠ x.dim

lemma re_bd (x : Class K) (g : K) : (x.char g).re ≤ x.dim :=
  (Complex.re_le_norm _).trans (x.norm_char_le g)

open scoped ComplexOrder in
lemma strict_re (x : Class K) (g : K) (hne : x.char g ≠ x.dim) :
    (x.char g).re < x.dim := by
  apply lt_of_le_of_ne (re_bd x g)
  intro e
  have h : 0 ≤ x.char g := Complex.re_eq_norm.mp
    ((Complex.re_le_norm _).antisymm ((x.norm_char_le g).trans e.ge))
  exact hne (Complex.ext (e.trans (Complex.natCast_re _).symm)
    (h.2.symm.trans (Complex.natCast_im _).symm))

lemma separate_compact (h : Separates K) {s : Set K} (hs : IsCompact s) (h1 : 1 ∉ s) :
    ∃ x : Class K, ∀ g ∈ s, (x.char g).re < x.dim := by
  let U (x : Class K) := {g | (x.char g).re < x.dim}
  have : Nonempty (Class K) := ⟨0⟩
  suffices ∃ x, s ⊆ U x by
    obtain ⟨x,hx⟩ := this
    exact ⟨x, fun _ hg => hx hg⟩
  apply hs.elim_directed_cover U
  · intro x; exact isOpen_lt (Complex.continuous_re.comp x.continuous_char) continuous_const
  · intro g hg
    obtain ⟨x,hx⟩ := h g (fun e => h1 (e ▸ hg))
    exact Set.mem_iUnion.mpr ⟨x,strict_re x g hx⟩
  · have hxy (x y : Class K) : U x ⊆ U (x+y) := by
      intro g hg; simp only [U, Set.mem_ofPred_eq, char_add, Pi.add_apply, Complex.add_re,
        dim_add, Nat.cast_add]
      exact add_lt_add_of_lt_of_le hg (re_bd y g)
    intro x y
    exact ⟨x+y,hxy ..,(add_comm x y).symm ▸ hxy y x⟩

section
variable {H : Type} [TopologicalSpace H] [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

private lemma peak (u v : H → ℝ) (x : H)
    (hu : Continuous u) (hv : Continuous v)
    (upos : ∀ g, 0 < u g) (vpos : 0 < v x)
    (h : ∀ g, v g ≤ 0 → u g < u x) :
    ∃ n : ℕ, 0 < ∫ g, v g * u g ^ n ∂μ := by
  by_cases hn : ∀ g, 0 ≤ v g
  · refine ⟨0, ?_⟩
    simpa using integral_pos_of_integrable_nonneg_nonzero (μ := μ)
      hv (hv.integrable_of_hasCompactSupport (.of_compactSpace _)) hn vpos.ne'
  push Not at hn
  obtain ⟨y,hy⟩ := hn
  obtain ⟨z,hz,maxz⟩ := (isClosed_le hv (continuous_const (y := 0))).isCompact.exists_isMaxOn
    ⟨y,hy.le⟩ hu.continuousOn
  obtain ⟨c,hzc,hcx⟩ := exists_between (h z hz)
  let a (g) := max 0 (min (v g) (u g-c))
  let b (g) := max 0 (-v g)
  have ha : Continuous a := continuous_const.max (hv.min (hu.sub continuous_const))
  have hb : Continuous b := continuous_const.max hv.neg
  have hai := ha.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hbi := hb.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have ap := integral_pos_of_integrable_nonneg_nonzero ha hai (fun _ => le_max_left ..)
    (ne_of_gt ((lt_min vpos (sub_pos.mpr hcx)).trans_le (le_max_right ..)))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((∫ g, b g ∂μ) / ∫ g, a g ∂μ)
    ((one_lt_div (upos z)).mpr hzc)
  rw [div_pow, div_lt_div_iff₀ ap (pow_pos (upos z) _)] at hn
  use n
  calc
    0 < ∫ g, a g * c^n - b g * u z ^ n ∂μ := by
      rw [integral_sub (hai.mul_const _) (hbi.mul_const _), integral_mul_const, integral_mul_const,
        sub_pos, mul_comm _ (c^n)]
      exact hn
    _ ≤ _ := ?_
  apply integral_mono ((hai.mul_const _).sub (hbi.mul_const _))
    ((hv.mul (hu.pow _)).integrable_of_hasCompactSupport (.of_compactSpace _))
  intro g
  change max 0 (min (v g) (u g-c)) * _ - max 0 (-v g) * _ ≤ _
  rcases le_total 0 (v g) with hp|hp
  · rw [max_eq_left (neg_nonpos.mpr hp), zero_mul, sub_zero]
    rcases le_total (u g) c with hlo|hhi
    · rw [max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr hlo)), zero_mul]
      exact mul_nonneg hp (pow_pos (upos g) _).le
    · have hc := (upos z).trans hzc
      exact mul_le_mul (max_le hp (min_le_left ..))
        (pow_le_pow_left₀ hc.le hhi _) (pow_pos hc _).le hp
  · rw [max_eq_right (neg_nonneg.mpr hp), max_eq_left ((min_le_left ..).trans hp), zero_mul,
      neg_mul, sub_neg_eq_add, zero_add]
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (upos g).le (maxz hp) _) hp

end

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

lemma re_int [MeasurableSpace H] [BorelSpace H] (z : Class H) :
    ((1 : Class H).homDim z : ℝ) = ∫ g, (z.char g).re ∂haarProb H := by
  rw [← homDim_toClass, toClass_one, ← rep_cl z, ← FRep.cl_one, FRep.Class.homDim_cl,
    FRep.homDim_one_left]
  have e : (∫ g, z.char g ∂haarProb H) = z.rep.fixedDim ⊤ := by
    simpa only [z.urep.char_rep] using z.rep.integral_char z.urep.isContinuous_rep
  change _ = ∫ g, RCLike.re (z.char g) ∂haarProb H
  rw [integral_re (z.continuous_char.integrable_of_hasCompactSupport (.of_compactSpace _)), e]
  simp

lemma occur_compact (sep : Separates K) (f : H →ₜ* K) (hf : Function.Injective f)
    (x : Class H) (hx : 0 < x.dim) :
    ∃ y : Class K, 0 < x.homDim (y.comp f) := by
  borelize H
  let v (g) := (x.dual.char g).re
  have hv : Continuous v := Complex.continuous_re.comp x.dual.continuous_char
  have hp : 0 < v 1 := by simp [v,hx]
  have hn : 1 ∉ f '' {g | v g ≤ 0} := by
    rintro ⟨g,hg,e⟩
    have h := hf (e.trans (map_one _).symm)
    subst g; exact hp.not_ge hg
  obtain ⟨t,ht⟩ := separate_compact sep
    ((isClosed_le hv continuous_const).isCompact.image f.continuous) hn
  let u (g) := 1 + 2 * ((t.dim : ℝ) + (t.char (f g)).re)
  have hu : Continuous u := continuous_const.add (continuous_const.mul
    (continuous_const.add (Complex.continuous_re.comp (t.continuous_char.comp f.continuous))))
  have up (g) : 0 < u g := by
    have := (Complex.abs_re_le_norm _).trans (t.norm_char_le (f g))
    unfold u; linarith [neg_abs_le (t.char (f g)).re]
  have bd (g) (hg : v g ≤ 0) : u g < u 1 := by
    unfold u; rw [map_one, char_one_group, Complex.natCast_re]
    linarith [ht (f g) ⟨g,hg,rfl⟩]
  obtain ⟨n,hn⟩ := peak (haarProb H) u v 1 hu hv up hp bd
  let y : Class K := 1 + ((2*t.dim) • 1 + (t+t.dual))
  have he (g) : y.char (f g) = u g := by
    have h (d : ℕ) : (d • (1 : Class K)).char (f g) = d := by
      change charHom _ _ _ = _
      simp
    unfold y
    rw [char_add, char_add, char_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, h, char_dual,
      Class.char_inv, Class.char_one, Pi.one_apply]
    apply Complex.ext <;> simp [u]
    ring
  use y^n
  have ef (g) : ((x.dual * (y^n).comp f).char g).re = v g * u g ^ n := by
    rw [char_mul, Pi.mul_apply, char_comp, char_pow, Pi.pow_apply, he, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [← ef] at hn
  rw [← re_int, homDim_mul_right, dual_dual, one_mul] at hn
  exact_mod_cast hn


open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

private lemma extend_line (f : W →ₜ* K)
    (t : K → ℝ) (ct : Continuous t) (add : ∀ a b, t (a*b) = t a + t b)
    (te : ∀ g, t (f g) = deg g)
    (x : Class W) (xd : x.dim = 1) (xk : Kills x (inertia W)) :
    ∃ y : Class K, y.comp f = x := by
  let z := x.char (frob W)
  have zn : ‖z‖ = 1 := (line_rules xd).2 _
  have z0 : z ≠ 0 := fun e => by simp [e] at zn
  let χ : K →ₜ* ℂ := {
    toFun g := Complex.exp (t g * Complex.log z)
    map_one' := by
      have h := add 1 1
      have : t 1 = 0 := by rw [one_mul] at h; linarith
      simp [this]
    map_mul' a b := by rw [add, Complex.ofReal_add, add_mul, Complex.exp_add]
    continuous_toFun := by fun_prop
  }
  have hu (g) : ‖χ g‖ = 1 := by
    change ‖Complex.exp _‖ = _
    simp [Complex.norm_exp, Complex.mul_re, Complex.log_re, zn]
  refine ⟨line χ hu, char_injective (funext fun g => ?_)⟩
  rw [char_comp, char_line, unram_eq xd xk g]
  change Complex.exp _ = _
  rw [te, Complex.ofReal_intCast, Complex.exp_int_mul, Complex.exp_log z0]

/-- Any irreducible on the Weil-like group occurs on restriction of a finite
unitary representation of any ambient maximally almost periodic group
(adjusting by an ambient time extending the Weil degree). -/
lemma occurrence (sep : Separates K) (f : W →ₜ* K) (hf : Function.Injective f)
    (t : K → ℝ) (ct : Continuous t) (add : ∀ a b, t (a*b) = t a + t b)
    (te : ∀ g, t (f g) = deg g)
    (x : Class W) (hx : x.Simple) : ∃ y : Class K, Part x (y.comp f) := by
  let i := inc (inertia W)
  obtain ⟨y,hy⟩ := occur_compact sep (f.comp i)
    (fun a b h => Subtype.ext (hf h))
    (x.comp i) (by rw [dim_comp]; exact dim_pos_of_simple hx)
  have h : Part 1 ((x.dual * y.comp f).comp i) := by
    rw [part_iff simple_one, comp_mul, comp_dual, comp_comp, homDim_mul_right, dual_dual, one_mul]
    exact hy
  obtain ⟨z,hz,pz,pk⟩ := find_comp i simple_one h
  have zk := kills_of_one _ hz pk
  obtain ⟨u,hu⟩ := extend_line f t ct add te z (dim_of_unram hz zk) zk
  use u.dual * y
  rw [part_iff hx, comp_mul, comp_dual, hu, homDim_mul_right, dual_dual, mul_comm x z,
    homDim_mul_left]
  exact (part_iff hz).mp pz

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel
