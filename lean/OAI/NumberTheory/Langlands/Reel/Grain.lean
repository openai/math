module

public import OAI.NumberTheory.Langlands.Stock
import OAI.Analysis.Langlands.Age.Tuned.TunedTrig
public import OAI.NumberTheory.Langlands.CompactURep
import OAI.NumberTheory.Langlands.FourierCorrelation
import OAI.Analysis.Langlands.Age.Bumps
import OAI.NumberTheory.Langlands.PNT.Operations
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-!
# Prime-number inputs to stock
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open GroupTheory.Langlands MeasureTheory.Langlands
open PNT _root_.MeasureTheory _root_.Filter Analysis.Langlands.Age
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K}

/-- GRH-strength PNT for every irreducible compact character.
No uniformity in the error constant required here. -/
@[expose] def Grain (C : Reel K) : Prop :=
  ∀ X : UDual C.base.G, HasSharpPNT PNT.primes
    (fun p => X.char (C.phiBase p)) (∫ k, X.char k ∂haarProb C.base.G)

private def avg {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (f : G → ℂ) (k : G) : ℂ :=
  ∫ l, f (l * k * l⁻¹) ∂haarProb G


private lemma integral_avg (f : C(C.base.G, ℂ)) :
    ∫ k, avg f k ∂haarProb _ = ∫ k, f k ∂haarProb _ := by
  unfold avg
  rw [integral_integral_swap]
  · have t l : (∫ k, f (l*k*l⁻¹) ∂haarProb _) = ∫ k, f k ∂haarProb _ :=
      (integral_mul_left_eq_self (fun x => f (x*l⁻¹)) l).trans (integral_mul_right_eq_self ..)
    simp [t]
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold Function.uncurry
    fun_prop

private lemma conjugate {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (x : G) : Continuous (fun g => g*x*g⁻¹) :=
  (continuous_mul_const x).mul continuous_inv

private lemma trig_law (h : C.Grain) (f : C(C.base.G, ℂ)) (hf : f ∈ trig _) :
    HasSharpPNT PNT.primes (fun p => avg f (C.phiBase p)) (∫ k, f k ∂haarProb _) := by
  refine trig_induction (p := fun f : C(C.base.G, ℂ) => HasSharpPNT PNT.primes
    (fun p => avg f (C.phiBase p)) (∫ k, f k ∂haarProb _)) ?_ ?_ ?_ hf
  · intro X A
    rw [← integral_avg]
    simp only [avg, X.integral_poly_conj,integral_const_mul]
    exact (h X).map (ContinuousLinearMap.mul ℝ ℂ A.trace)
  · simpa [avg] using HasPrimeLaw.zero (E := ℂ) _ PNT.primes
  · intro f g _ _ p q
    simp_rw [avg,ContinuousMap.add_apply]
    have t {f g : C.base.G → ℂ} (cf : Continuous f) (cg : Continuous g) :=
      integral_add (integrable_haarProb_continuous cf) (integrable_haarProb_continuous cg)
    rw [t f.continuous g.continuous]
    convert p.add q using 1
    funext
    exact t (f.continuous.comp (conjugate _)) (g.continuous.comp (conjugate _))

private lemma tuned_law (h : C.Grain) (good : C.good ∈ cofinite)
    {f : C.base.G → ℝ} (hf : Tuned f) :
    HasSharpPNT PNT.primes (C.good.indicator (C.classMean f)) (∫ k, f k ∂haarProb _) := by
  let g : C(C.base.G, ℂ) := ⟨_,hf.ofReal.continuous⟩
  have law := (trig_law h g (hf.ofReal.mem_trig g)).map Complex.reCLM
  change HasSharpPNT _ _ (∫ k, (f k : ℂ) ∂haarProb _).re at law
  rw [integral_complex_ofReal,Complex.ofReal_re] at law
  apply law.congr_cofinite
  filter_upwards [good] with p hp
  simp [Set.indicator_of_mem hp,classMean,avg,g,integral_complex_ofReal]


private def T (C : Reel K) (x : ℝ) (f : C.base.G → ℝ) :=
  x⁻¹ * PNT.primes.theta (C.good.indicator (C.classMean f)) x

private lemma mono {f g : C.base.G → ℝ} (cf : Continuous f) (cg : Continuous g)
    (le : f ≤ g) {x : ℝ} (hx : 0 < x) : T C x f ≤ T C x g := by
  unfold T
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun p _ => smul_le_smul_of_nonneg_left ?_ (PNT.primes.L_pos p).le
  by_cases hp : p ∈ C.good
  · rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp]
    unfold classMean
    exact integral_mono (integrable_haarProb_continuous (cf.comp (conjugate _)))
      (integrable_haarProb_continuous (cg.comp (conjugate _))) (fun _ => le _)
  rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem hp]

private lemma limit (h : C.Grain) (good : C.good ∈ cofinite)
    {f : C.base.G → ℝ} (cf : Continuous f) :
    Tendsto (fun x => T C x f) atTop (𝓝 (∫ k, f k ∂haarProb _)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have main {g : C.base.G → ℝ} (hg : Tuned g) (d : ∀ k, |g k - f k| ≤ ε/2) :
      ∀ᶠ x in atTop, dist (T C x g) (∫ k, f k ∂haarProb _) < ε := by
    have b : dist (∫ k, g k ∂haarProb _) (∫ k, f k ∂haarProb _) ≤ ε/2 := by
      rw [dist_eq_norm_sub,← integral_sub (integrable_haarProb_continuous hg.continuous)
        (integrable_haarProb_continuous cf)]
      simpa using norm_integral_le_of_norm_le_const
        (μ := haarProb _) (f := fun k => g k - f k) (.of_forall d)
    have l : Tendsto (fun x => T C x g) atTop (𝓝 (∫ k, g k ∂haarProb _)) :=
      (tuned_law h good hg).theta_limit
    filter_upwards [Metric.tendsto_nhds.mp l (ε/2) (by positivity)] with x hx
    exact (dist_triangle ..).trans_lt ((add_lt_add_of_lt_of_le hx b).trans_le (by linarith))
  obtain ⟨g,t,d⟩ := exists_tuned_approx cf (by positivity : 0 < ε/4)
  simp only [abs_lt] at d
  have l := t.sub (Tuned.const (ε/4))
  have r := t.add (Tuned.const (ε/4))
  filter_upwards [main l (fun k => abs_le.mpr (by constructor <;> linarith [d k])),
    main r (fun k => abs_le.mpr (by constructor <;> linarith [d k])),
    eventually_gt_atTop 0] with x lo hi hx
  have L := mono (C:=C) l.continuous cf (fun k => by linarith [d k]) hx
  have R := mono (C:=C) cf r.continuous (fun k => by linarith [d k]) hx
  rw [Real.dist_eq,abs_lt] at lo hi ⊢
  constructor <;> linarith

private lemma theta {f : C.base.G → ℝ} (z : ∀ l, C.paint l ≠ 1 → f l = 0) (x) :
    C.primes.theta (fun p => C.classMean f p) x =
      PNT.primes.theta (C.good.indicator (C.classMean f)) x := by
  refine Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn ?_ ?_ ?_
  · intro p hp
    exact (PNT.primes.mem_through).mpr (C.primes.mem_through.mp hp)
  · intro p hp no
    by_cases g : p ∈ C.good
    · have n : C.paint (C.phiBase p) ≠ 1 := fun e => no
        ⟨⟨p,g,e⟩, C.primes.mem_through.mpr (PNT.primes.mem_through.mp hp),rfl⟩
      rw [Set.indicator_of_mem g,classMean]
      simp [fun l => z (l*C.phiBase p*l⁻¹) (by simpa [mul_inv_eq_one] using n)]
    simp [g]
  · intro p _
    rw [Set.indicator_of_mem p.property.1]; rfl

private lemma sharp (h : C.Grain) (good : C.good ∈ cofinite) :
    HasSharpPNT C.primes (fun _ => (1 : ℝ)) (1 / C.mask.d) := by
  let s := C.paint ⁻¹' {1}
  let f := s.indicator (fun _ => (1 : ℝ))
  have z l (n : C.paint l ≠ 1) : f l = 0 := Set.indicator_of_notMem (show l ∉ s from n) _
  have t : Tuned f := by
    let a := ({1} : Set C.mask.G).indicator (fun _ => (1 : ℝ))
    have lc : IsLocallyConstant a := fun _ => isOpen_discrete _
    apply Tuned.locallyConstant
    have e : f = a ∘ C.paint := by
      funext x; by_cases hx : x ∈ s
      · exact (Set.indicator_of_mem hx _).trans
          (Set.indicator_of_mem (show C.paint x ∈ {1} from hx) (fun _ => (1:ℝ))).symm
      exact (Set.indicator_of_notMem hx _).trans
          (Set.indicator_of_notMem (show C.paint x ∉ {1} from hx) (fun _ => (1:ℝ))).symm
    rw [e]
    exact lc.comp_continuous C.paint.continuous
  let := borel C.mask.G
  have : BorelSpace C.mask.G := ⟨rfl⟩
  have m : MeasurableSet s := C.paint.continuous.measurable (measurableSet_singleton _)
  have a : (∫ g, f g ∂haarProb _) = 1 / C.mask.d := by
    rw [integral_indicator m,setIntegral_const]
    rw [(haarProb_preserving _ C.paint_surjective).measureReal_preimage
      (measurableSet_singleton _).nullMeasurableSet, haarProb_real_singleton,C.mask.card_G]
    simp
  rw [← a]
  apply (tuned_law h good t).of_theta_eq
  intro x hx
  rw [← theta z]
  congr 1
  funext p
  have u (l) : f (l*C.phiBase p*l⁻¹) = 1 := Set.indicator_of_mem
    (show _ ∈ s from show C.paint _ = 1 by simp [p.property.2]) _
  simp [classMean,u]

theorem Grain.quality (h : C.Grain) {D : Hub} (price : Price D C.F) (quad : ImagQuad C.hue)
    (good : C.good ∈ cofinite) (out : D.ℓ ∉ C.good) :
    C.Quality D.ℓ := by
  refine ⟨quad,good,out,fun k => price.mono (Nat.zero_le k),price.primary,price.growth,
    sharp h good,fun f hf z => ?_⟩
  simp_rw [theta z,Real.exp_neg]
  exact (limit h good hf).comp Real.tendsto_exp_atTop

end OAI.NumberTheory.Langlands.Reel
