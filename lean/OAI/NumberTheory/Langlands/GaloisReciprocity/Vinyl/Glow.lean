module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArtinLaw
public import OAI.NumberTheory.Langlands.Horizon
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Dial
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Disc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Clustered.Clusters

/-!
# Artin phase at any cofinite set: vague convergence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

open MeasureTheory.Langlands
open _root_.MeasureTheory _root_.Filter Set ArithmeticIntersections
open scoped Topology

variable (B : Base) (F : GField) (U : Set Nat.Primes)

/-- Literal vague convergence on ℝ (testing on continuous compactly supported functions). -/
def Glow : Prop :=
  ∀ s : Set F.G, ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun t => ∑' p,
      U.indicator (fun q =>
        deltaPrime q * (B.P.law q).real ((B.artin F).h q ⁻¹' s) *
          f (logPrime q - t)) p)
      atTop (𝓝 (Nat.card s / (Nat.card F.G : ℝ) * ∫ x, f x))

theorem uniform_haar (s : Set F.G) :
    (haarProb F.G).real s = Nat.card s / (Nat.card F.G : ℝ) := by
  let μ := haarProb F.G
  have one (g) : μ.real {g} = μ.real {1} := by
    simp only [measureReal_def]
    rw [← measure_preimage_mul μ g {g}]
    have e : (g * ·) ⁻¹' ({g} : Set F.G) = {1} := by ext; simp
    rw [e]
  have count (t : Set F.G) : μ.real t = Nat.card t * μ.real {1} := by
    let := Fintype.ofFinite t
    have e : (⋃ g : t, ({g.val} : Set F.G)) = t := by ext; simp
    nth_rw 1 [← e]
    rw [measureReal_iUnion_fintype (fun i j h => disjoint_singleton.mpr (fun w => h (Subtype.ext w)))
      (fun g => measurableSet_singleton _)]
    calc
      _ = ∑ _ : t, μ.real {1} := Finset.sum_congr rfl (fun _ _ => one _)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  have c : 1 = Nat.card F.G * μ.real {1} := by simpa using count univ
  rw [eq_div_iff (Nat.cast_ne_zero (R := ℝ).mpr (Nat.card_pos (α := F.G)).ne')]
  rw [count, mul_assoc, mul_comm _ (Nat.card F.G : ℝ), ← c, mul_one]

variable [B.Valid] [B.R.Grouping] [B.R.GroupingEval]

theorem continuous_art (p) : Continuous ((B.artin F).h p) :=
  (B.artinColors F).continuous_h p

def artMass : Nat.Primes → Measure F.G :=
  U.indicator (B.artin F).law

private instance artLaw_prob (p) : IsProbabilityMeasure ((B.artin F).law p) := by
  rw [(B.artin F).law_eq_map p (continuous_art B F p).measurable.aemeasurable]
  infer_instance

instance artMass_finite (p) : IsFiniteMeasure (artMass B F U p) := by
  unfold artMass
  by_cases h : p ∈ U
  · rw [indicator_of_mem h]; infer_instance
  · rw [indicator_of_notMem h]; infer_instance

theorem artMass_le (p) : (artMass B F U p).real univ ≤ 1 := by
  unfold artMass
  by_cases h : p ∈ U
  · rw [indicator_of_mem h, probReal_univ]
  · simp [h]

variable [HaveHorizonFrob]

theorem artHorizon (hu : U ∈ cofinite) : HorizonLaw (artMass B F U) := by
  have h : HorizonLaw (B.artin F).law := by
    have e : (B.artin F).law = frobLaw F := funext fun p => (B.artinColors F).law p
    rw [e]
    exact HaveHorizonFrob.law F
  have sp : IsSparse Uᶜ :=
    letI := (show Uᶜ.Finite from hu).fintype
    fun _ => (hasSum_fintype _).summable
  exact h.congr_sparse (fun _ => measureReal_le_one) (artMass_le B F U) sp
    (fun _ hp => (indicator_of_mem (notMem_compl_iff.mp hp) _).symm)

theorem glow (hu : U ∈ cofinite) : Glow B F U := by
  intro s f hf hs
  let test (x : TimeGroup F.G) := f x.1.toAdd * s.indicator 1 x.2
  have ct : Continuous test :=
    (hf.comp continuous_fst).mul
      ((show Continuous (s.indicator (1 : F.G → ℝ)) from
        continuous_of_discreteTopology).comp continuous_snd)
  have cs : HasCompactSupport test := by
    refine HasCompactSupport.of_support_subset_isCompact (hs.prod isCompact_univ) ?_
    intro x hx
    change _ * _ ≠ 0 at hx
    exact ⟨subset_tsupport f (left_ne_zero_of_mul hx),trivial⟩
  have lim := artHorizon B F U hu test ct cs
  have ms := s.toFinite.measurableSet
  have eq : ∫ x, test x ∂TimeGroup.kappa F.G =
      Nat.card s / (Nat.card F.G : ℝ) * ∫ x, f x := by
    rw [← uniform_haar, mul_comm]
    unfold test
    erw [TimeGroup.kappa, integral_prod_mul (fun x : Multiplicative ℝ => f x.toAdd) (s.indicator 1),
      integral_indicator_one ms]
    rfl
  rw [eq] at lim
  refine lim.congr fun t => tsum_congr fun p => ?_
  dsimp [test]
  rw [integral_const_mul, integral_indicator_one ms, artMass]
  by_cases h : p ∈ U
  · rw [indicator_of_mem h, indicator_of_mem h]
    erw [measureReal_def, (B.artin F).law_eq_map p (continuous_art B F p).measurable.aemeasurable, Measure.map_apply (continuous_art B F p).measurable ms]
    rw [mul_assoc, mul_comm (f _)]
    rfl
  · simp [h]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

/-! A tape witnessing all finite phases. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
open ArithmeticIntersections Set _root_.Filter

variable (B : Base) {R : Type} {T : ETape B.P 0.54}

structure Shifts (d : Disc R) (c : T.Color d.F) (v : FinPlace ℚ) : Prop where
  graph : DialsAt c v.p
  continuous : Continuous ((B.artin d.F).h v.p)
  jumps : Jumps c v.p ((B.artin d.F).h v.p)
  arithmetic (e) : IsConj ((B.artin d.F).h v.p e) (d.F.proj (v.loc.galMap (AbsGal.aFrob _)))
  sound (e) (j : ℤ) : d.c ((B.artin d.F).h v.p e ^ j) = d.sound v j

structure Shines (d : Disc R) (c : T.Color d.F) : Prop where
  valid : c.Valid
  discount : Discount c
  dial (A w) : Dial (c.cell A w)
  shifts (v : FinPlace ℚ) : d.Unram v → Shifts B d c v
  glow (U : Set Nat.Primes) : U ∈ cofinite → Glow B d.F U

/-- The tape exists even uniformly, colors for any disc. -/
def Light : Prop :=
  ∀ (B : Base) [B.Valid],
    B.R.Full ∧ ∃ T : ETape B.P 0.54, T.Valid ∧ T.mult = 1 ∧
      ∀ {R : Type} (d : Disc R), ∃ c : T.Color d.F, Shines B d c

/-- Bridge between Galois-local readings and finite-place arithmetic. -/
def SoundCheck (d : Disc R) : Prop :=
  ∀ v : FinPlace ℚ, d.Unram v → ∀ w : FinPlace d.F, w.p = v.p →
    w.ramIdx ℚ = 1 ∧ IsConj (w.arFrob ℚ) (d.F.proj (v.loc.galMap (AbsGal.aFrob _)))

theorem shines [B.Valid] [B.R.Grouping] [B.R.GroupingEval] [HaveHorizonFrob]
    (d : Disc R) (check : SoundCheck d) (c : T.Color d.F) (ht : T.Valid)
    (hm : T.mult = 1) (hc : c.Valid) (cluster : c.Clustered (B.pal d.F)) :
    Shines B d c := by
  refine ⟨hc, discount hm hc, dial_color hc, ?_, fun U => glow _ _ U⟩
  intro v hv
  have loc : c.LocalAt v.p ((B.artin d.F).h v.p) := by
    refine cluster.unramified _ _ (fun w eq => (check v hv w eq).1) ?_
    intro w _ e pick
    have : B.sector v.p e d.F = w := B.sector_eq_iff.mpr pick
    rw [B.artin_h, this]
  have arith (e) : IsConj ((B.artin d.F).h v.p e) (d.F.proj (v.loc.galMap (AbsGal.aFrob _))) := by
    rw [B.artin_h]
    exact (check v hv _ (B.p_sector ..)).2
  refine ⟨dialsAt ht hc loc, continuous_art .., jumps loc, arith, fun e j => ?_⟩
  obtain ⟨x,hx⟩ := isConj_iff.mp (arith e)
  rw [Disc.sound, Disc.play, map_zpow, ← hx, conj_zpow, d.cyclic _ x⁻¹, inv_mul_cancel_left]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
