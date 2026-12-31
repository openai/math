module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveForm
import OAI.NumberTheory.Langlands.Riesz
import OAI.NumberTheory.Langlands.Distribution
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.LieInstance
import OAI.LieTheory.Langlands.Bump

/-!
# Uniqueness in the Lévy decomposition

-/

public section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands

open Filter _root_.MeasureTheory
open scoped Topology
open LieAlg

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsMatrixLie G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [IsMatrixLie H] [BorelSpace H]

omit [MeasurableSpace G] [BorelSpace G] in
private lemma testsOffOne_group :
    TestsOffOne (fun f : G → ℝ => IsGroupTest f ∧ 1 ∉ tsupport f) where
  continuous h := h.1.continuous
  compact h := h.1.hasCompactSupport
  away h := h.2
  bump := by
    intro K U hK hU hn hs
    obtain ⟨f, hd, hk, hf, hb, he⟩ :=
      exists_smooth_tsupport hK (hU.mem_nhdsSet.mpr hs)
    exact ⟨f, ⟨⟨hd, hk⟩, mt (@hf 1) hn⟩, hb, fun x hx => subset_of_mem_nhdsSet he hx, hf⟩

lemma FiniteOffOne.ext_of_test {μ ν : Measure G} (hμ : FiniteOffOne μ)
    (hν : FiniteOffOne ν) (h : ∀ f : G → ℝ, IsGroupTest f → 1 ∉ tsupport f →
      (∫ g, f g ∂μ) = ∫ g, f g ∂ν) : μ = ν :=
  hμ.ext_of_integral hν testsOffOne_group (fun f hf => h f hf.1 hf.2)

namespace ArithmeticIntersections.IsWaveForm

variable {W W' : LieWave G} {V : LieWave H}

lemma push_Ω (h : IsWaveForm W) (h' : IsWaveForm V) (φ : TimeGroup G →ₜ* TimeGroup H)
    (hφ : IsProperMap φ) (e : EqOnTest (fun f => W.L (f ∘ φ)) V.L) :
    mapOffOne φ W.Ω = V.Ω := by
  refine (h.finiteOffOne.push hφ (map_one φ)).ext_of_test h'.finiteOffOne ?_
  intro f hf hne
  have hf₁ := notMem_tsupport_iff_eventuallyEq.mp hne
  have hne' : 1 ∉ tsupport (f ∘ φ) := notMem_tsupport_iff_eventuallyEq.mpr
    (hf₁.comp_tendsto (by simpa only [map_one] using hφ.continuous.tendsto 1))
  rw [integral_mapOffOne hφ.continuous.measurable hf.continuous.aestronglyMeasurable hf₁.eq_of_nhds,
    ← h'.off_real hf hne, ← h.off_real (hf.comp_hom φ hφ) hne']
  exact congrArg Complex.re (e hf.ofReal)

lemma unique_Ω (h : IsWaveForm W) (h' : IsWaveForm W') (e : EqOnTest W.L W'.L) :
    W.Ω = W'.Ω := by
  rw [← h.finiteOffOne.map_id]
  exact h.push_Ω h' (ContinuousMonoidHom.id _) isProperMap_id e

lemma push_diff (h : IsWaveForm W) (h' : IsWaveForm V) (φ : TimeGroup G →ₜ* TimeGroup H)
    (hφ : IsProperMap φ) (e : EqOnTest (fun f => W.L (f ∘ φ)) V.L)
    {f : TimeGroup H → ℝ} (hf : IsGroupTest f) (hs : ∀ z, f z⁻¹ = f z) (hf₁ : f 1 = 0) :
    W.diff (f ∘ φ) = V.diff f := by
  have eq : W.Lreal (fun z => f (φ z)) = V.Lreal f := congrArg Complex.re (e hf.ofReal)
  rw [(h.decomp_real (hf.comp_hom φ hφ) (by simp [hs]) (by simp [hf₁])).2,
    (h'.decomp_real hf hs hf₁).2, ← h.push_Ω h' φ hφ e,
    integral_mapOffOne hφ.continuous.measurable hf.continuous.aestronglyMeasurable hf₁] at eq
  exact add_left_cancel eq

omit [MeasurableSpace G] [BorelSpace G] in
private lemma test_rank_one (l : LieAlg G →L[ℝ] ℝ) :
    ∃ f : TimeGroup G → ℝ, IsGroupTest f ∧ (∀ z, f z⁻¹ = f z) ∧ f 1 = 0 ∧
      ∀ X : LieAlg G, iteratedDeriv 2 (fun t : ℝ => f (1, LieAlg.exp (t • X))) 0 = l X ^ 2 := by
  let p (z : TimeGroup G) := l (log z.2)
  have hp : IsCAt ⊤ p 1 :=
    IsCAt.comp_hom (f := fun g => l (log g))
      (φ := ContinuousMonoidHom.snd (Multiplicative ℝ) G) (isCAt_log.clm l)
  obtain ⟨b, hd, hk, hs, _, he⟩ :=
    exists_smooth_tsupport_local (s := {z | IsCAt ⊤ p z}) (hp.eventually (by simp))
  have hb : IsGroupTest (b * p) := by
    refine ⟨isC_of_tsupport fun z hz => (hd.isCAt z).mul ?_, hk.mul_right⟩
    exact (show IsCAt ⊤ p z from hs (tsupport_mul_subset_left hz)).of_le le_top
  let q := (b * p) * (b * p)
  have hq : IsGroupTest q := hb.mul_right hb.smooth
  have hqexp : ∀ᶠ X : LieAlg G in 𝓝 0, q (1, exp X) = l X ^ 2 := by
    have ht : Tendsto (fun X => ((1, exp X) : TimeGroup G)) (𝓝 0) (𝓝 1) := by
      simpa using! (continuous_const.prodMk continuous_exp :
        Continuous (fun X => ((1, exp X) : TimeGroup G))).tendsto 0
    filter_upwards [ht.eventually he, eventually_log_exp] with X h1 h2
    simp [q, p, h1, h2, sq]
  let f z := (1/4 : ℝ) * (q z + q z⁻¹)
  have hf : IsGroupTest f := (hq.add hq.comp_inv).const_smul (1/4 : ℝ)
  have hz : q 1 = 0 := by simpa using! hqexp.self_of_nhds
  refine ⟨f, hf, fun z => by simp [f, add_comm], by simp [f, hz], fun X => ?_⟩
  have e : (fun t : ℝ => f (1, exp (t • X))) =ᶠ[𝓝 0] fun t => l X ^ 2 / 2 * t ^ 2 := by
    have ht : Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 0) :=
      by simpa using! (continuous_id'.smul (continuous_const (y := X))).tendsto (0 : ℝ)
    have hn : Tendsto (fun t : ℝ => -(t • X)) (𝓝 0) (𝓝 0) := by simpa using ht.neg
    filter_upwards [ht.eventually hqexp, hn.eventually hqexp] with t h1 h2
    have e' (g : G) : ((1, g) : TimeGroup G)⁻¹ = (1, g⁻¹) :=
      Prod.ext inv_one rfl
    simp only [f, e', ← exp_neg, h1, h2, map_neg, map_smul, smul_eq_mul]
    ring
  rw [e.iteratedDeriv_eq, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  norm_num [Nat.descFactorial]

lemma push_pureJump (h : IsWaveForm W) (h' : IsWaveForm V) (φ : TimeGroup G →ₜ* TimeGroup H)
    (hφ : IsProperMap φ) (e : EqOnTest (fun f => W.L (f ∘ φ)) V.L)
    (hj : W.PureJump) : V.PureJump := by
  rw [V.pureJump_iff]
  ext l
  obtain ⟨f, hf, hs, hf₁, hl⟩ := test_rank_one l
  have hz : V.diff f = 0 := (h.push_diff h' φ hφ e hf hs hf₁).symm.trans (hj.diff_eq_zero _)
  rw [V.diff_eq_iteratedDeriv hf.smooth] at hz
  simp_rw [hl] at hz
  exact hz

lemma push_A (h : IsWaveForm W) (h' : IsWaveForm V) (φ : TimeGroup G →ₜ* TimeGroup H)
    (hφ : IsProperMap φ) (e : EqOnTest (fun f => W.L (f ∘ φ)) V.L)
    (D : LieAlg G → LieAlg H)
    (hD : ∀ X t, φ (1, LieAlg.exp ((t : ℝ) • X)) = (1, LieAlg.exp (t • D X)))
    (l : LieAlg H →L[ℝ] ℝ) :
    (∑ i, l (D (W.X i)) ^ 2) = V.A l := by
  obtain ⟨f, hf, hs, hf₁, hl⟩ := test_rank_one l
  have eq : W.diff (fun z => f (φ z)) = V.diff f := h.push_diff h' φ hφ e hf hs hf₁
  rw [W.diff_eq_iteratedDeriv (hf.comp_hom φ hφ).smooth,
    V.diff_eq_iteratedDeriv hf.smooth] at eq
  simp_rw [hD, hl] at eq
  exact eq

lemma unique_A (h : IsWaveForm W) (h' : IsWaveForm W') (e : EqOnTest W.L W'.L) :
    W.A = W'.A := by
  ext l
  exact h.push_A h' (ContinuousMonoidHom.id _) isProperMap_id e id (by intros; rfl) l

lemma Ad (h : IsWaveForm W) (g : G) (l : LieAlg G →L[ℝ] ℝ) :
    (∑ i, l (LieAlg.Ad g (W.X i)) ^ 2) = W.A l := by
  let k : TimeGroup G := (1, g)
  let φ : TimeGroup G →ₜ* TimeGroup G :=
    { (MulAut.conj k).toMonoidHom with
      continuous_toFun := show Continuous (fun z => k * z * k⁻¹) by fun_prop }
  have hφ : IsProperMap φ :=
    ((Homeomorph.mulLeft k).trans (Homeomorph.mulRight k⁻¹)).isProperMap
  refine h.push_A h φ hφ (fun _ hf => h.central k hf) (LieAlg.Ad g) ?_ l
  intro X t
  rw [← map_smul, LieAlg.exp_Ad]
  exact Prod.ext (by change 1 * 1 * 1⁻¹ = (1 : Multiplicative ℝ); simp) rfl

end ArithmeticIntersections.IsWaveForm

end OAI.NumberTheory.Langlands
