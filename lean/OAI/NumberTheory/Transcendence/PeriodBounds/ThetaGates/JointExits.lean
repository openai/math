module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DiskBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomains
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UnboundedExits
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitTails
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PoissonExtension
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.EntropyBounds

/-!
# Joint exits from perforated domains

Assembly of the Voyage estimates, and of the ledger for the exit
estimate. Exponential moments are available directly (WireEmbedding) for
exit laws, not just Brownian paths; inherit them for disk exits and
derive costs on any voyage. To assemble the voyages themselves,
use decoding from Soundings per disk and rim avoidance; conveniently
our `last` values are everywhere-valid while the law is understood
as usual up to null sets.

Also `DiskCostEstimate`: extraction from CuspComparison Reports.

See also Recast / Reports / CuspLimits.LandingProof on integrability
of particular powers (here via joint continuous observables).
-/

noncomputable section
open Set Metric Filter MeasureTheory Real
open scoped Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.NumberTheory.Transcendence.Schanuel OAI.Analysis.Harmonic

local notation "μ" => OAI.Analysis.Harmonic.circleMeasure
local notation "𝔻" => ball (0:ℂ) 1
local notation "𝕚" => UpperHalfPlane.I

variable {ι : Type}

/-! ## Joining excursive disks -/

lemma wake [Fintype ι] {s : ι → Set ℂ} {x : ι → ℂ}
    {f : ℂ → ι → ℂ} {b : Circle → ι → ℂ}
    (good : ∀ i, Excursion (s i) (x i) (fun z => f z i) (fun ζ => b ζ i)) :
    DifferentiableOn ℂ f 𝔻 ∧ Trace f b ∧ f 0 = x := by
  refine ⟨differentiableOn_pi.mpr (fun i => (good i).holo), ⟨?_,?_⟩,
    funext fun i => (good i).center⟩
  · refine (Bornology.IsBounded.pi (fun i => (good i).trace.bounded)).subset ?_
    rintro _ ⟨z,hz,rfl⟩ i _
    exact ⟨z,hz,rfl⟩
  · filter_upwards [ae_all_iff.mpr (fun i => (good i).trace.radial)] with ζ h
    exact tendsto_pi_nhds.mpr h

lemma Excursion.congr {s z f b} (e : Excursion s z f b) {a : Circle → ℂ}
    (h : a =ᵐ[μ] b) : Excursion s z f a where
  trace := ⟨e.trace.bounded, by
    filter_upwards [e.trace.radial,h] with ζ r eq; rwa [eq]⟩
  holo := e.holo
  center := e.center
  measurable := e.measurable.congr h.symm
  law hz := (Measure.map_congr h).symm ▸ e.law hz
  outside hz := h.trans (e.outside hz)

variable {τ : ℍ} {β : Plane ℝ} {k R : ℝ} {x : ι → ℂ}

namespace Truncation

variable {Ω : Set ℂ}

lemma moat (h : Truncation τ β k R x Ω) :
    LatticeComplement Ω (basis τ) (Z τ β) (holeRadius 2 k) where
  pos := hole_pos ..
  op := h.isOpen
  bd := h.bounded
  avoids := by simpa only [knotPoint_eq] using h.avoids

lemma bay (h : Truncation τ β k R x Ω) :
    ExteriorBallDomain (sound τ β k Ω) := by
  rw [sound,perforate_eq]
  exact holes_bay (convBay h.isOpen h.bounded h.convex) (knot_closed ..) (hole_pos ..)

lemma separate (h : Truncation τ β k R x Ω) {z} (hz : z ∈ closure Ω)
    {m n} (d : dist z (knotPoint τ β m) ≤ holeRadius 2 k)
    (d' : dist z (knotPoint τ β n) ≤ holeRadius 2 k) :
    m = n := by
  simp only [knotPoint_eq] at d d'
  exact h.moat.unique hz d d'

lemma arc (h : Truncation τ β k R x Ω) (i : ι) {f b}
    (e : Excursion (sound τ β k Ω) (x i) f b) :
    ∃ (l : Circle → ℂ) (j : Circle → Plane ℤ), l =ᵐ[μ] b ∧
      Measurable l ∧ Measurable j ∧ ∀ ζ, l ζ ∈ closure Ω ∧
        (l ζ ∈ Ω → dist (l ζ) (knotPoint τ β (j ζ)) ≤ holeRadius 2 k) := by
  apply decode h.isOpen e.measurable
  by_cases m : x i ∈ sound τ β k Ω
  · filter_upwards [ae_of_ae_map e.measurable (e.law m).support] with ζ s
    exact ⟨closure_mono sound_sub s.1, (h.bay.isOpen.frontier_eq ▸ s).2⟩
  · filter_upwards [e.outside m] with ζ eq
    exact eq.symm ▸ show x i ∈ _ from ⟨subset_closure (h.start i),m⟩

lemma finite (h : Truncation τ β k R x Ω) :
    {n : Plane ℤ | ∃ z ∈ closure Ω, dist z (knotPoint τ β n) ≤ holeRadius 2 k}.Finite := by
  refine h.moat.finite.subset ?_
  rintro n ⟨z,hz,d⟩
  rw [knotPoint_eq] at d
  exact subset_closure (h.moat.inner hz d)

end Truncation

variable [Fintype ι]

lemma assemble {Ω : ι → Set ℂ}
    (trunc : ∀ i, Truncation τ β k R (fun _ : Unit => x i) (Ω i))
    (f : ι → ℂ → ℂ) (b : ι → Circle → ℂ)
    (he : ∀ i, Excursion (sound τ β k (Ω i)) (x i) (f i) (b i)) :
    ∃ v : Voyage τ β k R x, v.outer = Ω ∧
      (∀ z i, v.ship z i = f i z) ∧ (∀ᵐ ζ ∂μ, ∀ i, v.last ζ i = b i ζ) := by
  classical
  choose l j eq lm jm spec using fun i => (trunc i).arc () (he i)
  let hit := {ζ | ∀ i, l i ζ ∈ Ω i}
  have hm : MeasurableSet hit := by
    rw [show hit = _ from Set.ofPred_forall _]
    exact .iInter (fun i => (lm i) (trunc i).isOpen.measurableSet)
  let knot : Circle → ι → Plane ℤ := fun ζ => if ζ ∈ hit then (fun i => j i ζ) else 0
  have ok ζ (h : ζ ∈ hit) (i : ι) :
      dist (l i ζ) (knotPoint τ β (knot ζ i)) ≤ holeRadius 2 k := by
    simpa [knot,h] using (spec i ζ).2 (h i)
  have good i := (he i).congr (eq i)
  obtain ⟨d,t,c⟩ := wake (f := Function.swap f) (b := Function.swap l) good
  refine ⟨{
    outer := Ω
    trunc := trunc
    ship := Function.swap f
    last := Function.swap l
    exc := good
    center := c
    trace := t
    holo := d
    last_mem := fun ζ i => (spec i ζ).1
    last_bounded := ?_
    last_meas := Measurable.of_eval lm
    hit := hit
    hit_meas := hm
    knot := knot
    knot_meas := (Measurable.of_eval jm).ite hm measurable_const
    knot_finite := ?_
    success := ok
    failure := ?_
    fail_zero := fun ζ h => ite_eq_right h
  }, rfl, fun _ _ => rfl, ae_all_iff.mpr eq⟩
  · exact (Bornology.IsBounded.pi (fun i => (trunc i).bounded.closure)).subset
      (range_subset_iff.mpr (fun ζ i _ => (spec i ζ).1))
  · refine ((Set.Finite.pi' (fun i => (trunc i).finite)).insert 0).subset ?_
    rintro _ ⟨ζ,rfl⟩
    by_cases h : ζ ∈ hit
    · exact .inr fun i => ⟨_,(spec i ζ).1,ok ζ h i⟩
    · exact .inl (ite_eq_right h)
  · intro ζ h
    obtain ⟨i,m⟩ := not_forall.mp h
    exact ⟨i,(spec i ζ).1, fun g => m (interior_subset g)⟩

lemma depart [Sail]
    (clear : ‖(basis τ).symm.toContinuousLinearMap‖ * holeRadius 2 k < 1/2) :
    ∃ v : Voyage τ β k R x, v.Common ∧
      ∀ i, (x i ∈ sound τ β k (v.outer i) →
              MapsTo (fun z => v.ship z i) (ball 0 1) (sound τ β k (v.outer i))) ∧
           (x i ∉ sound τ β k (v.outer i) → ∀ z, v.ship z i = x i) := by
  obtain ⟨r,xr⟩ := (Set.finite_range x).isBounded.subset_ball 0
  obtain ⟨Ω,pr,sub,op,bd,cv,av⟩ := truncate (basis τ) clear (max R r) (Z τ β)
  have tr : Truncation τ β k R x Ω := ⟨op,bd,cv,
    fun i => sub <| ball_subset_ball (le_max_right _ _) (xr (mem_range_self i)),
    (ball_subset_ball (le_max_left R r)).trans sub,
    by simpa only [knotPoint_eq]⟩
  choose f b e a c using fun i => Sail.disk _ tr.bay (x i)
  obtain ⟨v,o,s,-⟩ := assemble
    (fun i => { tr with start := fun _ => tr.start i }) f b e
  refine ⟨v, ⟨Ω, fun _ => congrFun o _, pr, tr⟩, ?_⟩
  rw [o]
  intro i
  simp only [s]
  exact ⟨a i, fun m z => congrFun (c i m) z⟩

/-! ## Tail and moments -/

namespace Voyage

variable (v : Voyage τ β k R x)

/-- Integrability of functions continuous in last and arbitrary in knot. -/
public lemma observable {g : ((ι → ℂ) × (ι → Plane ℤ)) → ℝ}
    (c : Continuous g) :
    Integrable (fun ζ => g (v.last ζ, v.knot ζ)) μ := by
  obtain ⟨C,b⟩ := ((v.last_bounded.isCompact_closure.prod
    v.knot_finite.isCompact).image c.norm).bddAbove
  exact Integrable.of_bound
    (c.measurable.comp (v.last_meas.prodMk v.knot_meas)).aestronglyMeasurable C
    (.of_forall fun ζ => b (mem_image_of_mem _
      ⟨subset_closure (mem_range_self ζ), mem_range_self ζ⟩))

lemma via_last (i) (g : ℂ → ℝ) (c : Continuous g) :
    Integrable (fun ζ => g (v.last ζ i)) μ :=
  v.observable (g := fun p => g (p.1 i)) (by fun_prop)

lemma powers (i) (n : ℕ) :
    Integrable (fun ζ => dist (v.last ζ i) (x i) ^ n) μ ∧
    Integrable (fun ζ => ‖v.last ζ i‖ ^ n) μ ∧
    Integrable (fun ζ => ‖inc (v.knot ζ i)‖ ^ n) μ :=
  ⟨v.via_last i (fun z => dist z (x i) ^ n) (by fun_prop),
    v.via_last i (fun z => ‖z‖ ^ n) (by fun_prop),
    v.observable (g := fun p => ‖inc (p.2 i)‖ ^ n)
      (by have := inc_isometry.continuous; fun_prop)⟩

def width (D : ℝ) := 2 * WireEmbedding.width D 2

lemma wide {D} (hd : 1 ≤ D) : 1 ≤ width D :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (WireEmbedding.wide hd (by norm_num))

def steps (D : ℝ) (i : ι) (ζ : Circle) :=
  dist (v.last ζ i) (x i) / (width D * √k)

lemma steps_i (D i) : Integrable (fun ζ => exp (v.steps D i ζ)) μ :=
  v.via_last i (fun z => exp (dist z (x i) / (width D * √k))) (by fun_prop)

variable {D : ℝ}

lemma steps_short [Perron] (hk : 1 ≤ k)
    (hd : 1 ≤ D) (bd : ‖(basis τ).toContinuousLinearMap‖ ≤ D) (i) :
    (∫ ζ, exp (v.steps D i ζ) ∂μ) ≤ 8 := by
  by_cases mi : x i ∈ sound τ β k (v.outer i)
  · have b := v.trunc i
    change (∫ ζ, exp (dist (v.last ζ i) (x i) / (width D * √k)) ∂μ) ≤ 8
    have c : Continuous (fun z => exp (dist z (x i) / (width D * √k))) := by fun_prop
    rw [← integral_map (v.exc i).measurable c.aestronglyMeasurable]
    refine WireEmbedding.exponential b.bay hd (by norm_num) hk ?_ mi ((v.exc i).law mi)
    rw [sound,knotPoint_eq]
    exact (WireEmbedding.perforation (convBay b.isOpen b.bounded b.convex) _
      (hole_pos 2 k) (basis τ) bd _).2
  · have eq : (fun ζ => exp (v.steps D i ζ)) =ᵐ[μ] (fun _ => 1) := by
      filter_upwards [(v.exc i).outside mi] with ζ e
      simp [steps,e]
    rw [integral_congr_ae eq]; norm_num

lemma cost_bound [Perron] (hk : 1 ≤ k) (hd : 1 ≤ D)
    (bd : ‖(basis τ).toContinuousLinearMap‖ ≤ D)
    {B : ℝ} (hx : ∀ i, ‖x i‖ ≤ B * √k) :
    circleMeasure.real v.hitᶜ ≤ Fintype.card ι *
      (8 * exp (B / width D) * exp (-(width D)⁻¹ * R / √k)) := by
  have w := wide hd
  let t := exp ((R - B * √k) / (width D * √k))
  let events i := {ζ | t ≤ exp (v.steps D i ζ)}
  have sub : v.hitᶜ ⊆ ⋃ i, events i := by
    intro ζ bad
    obtain ⟨i,m⟩ := v.failure ζ bad
    apply mem_iUnion.mpr
    refine ⟨i,exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))⟩
    have far : R ≤ ‖v.last ζ i‖ := by
      by_contra! d
      exact m.2 (interior_maximal (v.trunc i).contains isOpen_ball (by simpa))
    linarith only [norm_sub_norm_le (v.last ζ i) (x i), dist_eq_norm (v.last ζ i) (x i), far, hx i]
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le events).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ 8 / t := (le_div_iff₀' (exp_pos _)).mpr <|
      (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => (exp_pos _).le)
        (v.steps_i D i) t).trans (v.steps_short hk hd bd i)
    _ = _ := by
      rw [mul_assoc, ← exp_add, div_eq_mul_inv, ← exp_neg]
      congr 2
      field_simp
      ring

/-- Also assume D absorbs B, beta, inverse chart bound. -/
def factor (D : ℝ) := D * (D + 2 + width D)

lemma factor_one (hd : 1 ≤ D) : 1 ≤ factor D :=
  one_le_mul_of_one_le_of_one_le hd (by linarith only [hd,wide hd])

def cost (D : ℝ) := 8 * (factor D)^4 * 24 * exp 1

lemma cost_one (hd : 1 ≤ D) : 1 ≤ cost D :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (factor_one hd))) (by norm_num))
    (one_le_exp_iff.mpr zero_le_one)

/-- Use the same envelope for knot, exit and displacement. -/
def hood (D : ℝ) i ζ := factor D * √k * (1 + v.steps D i ζ)

lemma hood_bound (hk : 1 ≤ k) (hd : 1 ≤ D)
    (bi : ‖(basis τ).symm.toContinuousLinearMap‖ ≤ D)
    (bh : ‖β‖ ≤ D) (hx : ∀ i, ‖x i‖ ≤ D * √k) (i ζ) :
    dist (v.last ζ i) (x i) ≤ v.hood D i ζ ∧
    ‖v.last ζ i‖ ≤ v.hood D i ζ ∧
    ‖inc (v.knot ζ i)‖ ≤ v.hood D i ζ := by
  have w := wide hd
  have h : 0 ≤ v.steps D i ζ := by unfold steps; positivity
  let d := dist (v.last ζ i) (x i)
  let m := d + (D+2) * √k
  have dm : d ≤ m := le_add_of_nonneg_right (by positivity)
  have big : D * m ≤ v.hood D i ζ := by
    have dd : d = width D * √k * v.steps D i ζ :=
      (mul_div_cancel₀ _ (by positivity)).symm
    dsimp [m,hood,factor]
    rw [dd]
    linear_combination (D * width D * √k) * (zero_le_one' ℝ) +
      (D * (D+2) * √k) * h
  have lo : m ≤ v.hood D i ζ :=
    (le_mul_of_one_le_left (dist_nonneg.trans dm) hd).trans big
  have l : ‖v.last ζ i‖ + 2 ≤ m := by
    dsimp [m,d]
    rw [dist_eq_norm]
    linarith only [norm_sub_norm_le (v.last ζ i) (x i), hx i, one_le_sqrt.mpr hk]
  refine ⟨dm.trans lo, (by linarith only [l,lo]), ?_⟩
  by_cases g : ζ ∈ v.hit
  · apply (knot_norm hk bi (v.success ζ g i)).trans
    linear_combination D*l + big + bh
  · rw [v.fail_zero ζ g, Pi.zero_apply, inc_zero,norm_zero]
    exact (dist_nonneg.trans dm).trans lo

lemma moment [Perron] (hk : 1 ≤ k)
    (hd : 1 ≤ D) (bd : ‖(basis τ).toContinuousLinearMap‖ ≤ D)
    (i : ι) {f : Circle → ℝ} (nn : ∀ ζ, 0 ≤ f ζ)
    (small : ∀ ζ, f ζ ≤ v.hood D i ζ)
    {n : ℕ} (hn : n ≤ 4) :
    (∫ ζ, f ζ ^ n ∂μ) ≤ cost D * (√k)^n := by
  let C := (factor D)^4 * (√k)^n
  have f1 := factor_one hd
  have C0 : 0 ≤ C := by unfold C; positivity
  have w := wide hd
  calc
    _ ≤ ∫ ζ, (C * 24 * exp 1) * exp (v.steps D i ζ) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun ζ => pow_nonneg (nn ζ) n)
        ((v.steps_i D i).const_mul _) (.of_forall fun ζ => ?_)
      apply (pow_le_pow_left₀ (nn ζ) (small ζ) n).trans
      dsimp only
      rw [hood,mul_pow,mul_pow,mul_assoc (C*24), ← exp_add, mul_assoc C]
      have s : 0 ≤ v.steps D i ζ := by unfold steps; positivity
      have fac : (n.factorial : ℝ) ≤ 24 := by exact_mod_cast Nat.factorial_le hn
      apply mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ f1 hn)
        (by positivity)) _ (by positivity) C0
      exact ((div_le_iff₀' (by positivity)).mp
        (Real.pow_div_factorial_le_exp (1 + v.steps D i ζ) (by positivity) n)).trans
        (mul_le_mul_of_nonneg_right fac (by positivity))
    _ ≤ C * 24 * exp 1 * 8 := by
      rw [integral_const_mul]
      gcongr
      exact v.steps_short hk hd bd i
    _ = _ := by unfold C cost; ring

lemma fair [Perron] (hk : 1 ≤ k)
    (hd : 1 ≤ D) (bd : ‖(basis τ).toContinuousLinearMap‖ ≤ D)
    (bi : ‖(basis τ).symm.toContinuousLinearMap‖ ≤ D)
    (bh : ‖β‖ ≤ D) (hx : ∀ i, ‖x i‖ ≤ D * √k)
    {ε : ℝ} (low : circleMeasure.real v.hitᶜ ≤ ε) :
    Fair v (cost D) ε := by
  have s := sq_sqrt (by positivity : 0 ≤ k)
  have t : (√k)^4 = k^2 := by rw [show 4 = 2*2 from rfl, pow_mul,s]
  have h := v.hood_bound hk hd bi bh hx
  refine ⟨low, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · apply le_trans (v.moment hk hd bd i (fun _ => norm_nonneg _)
      (fun ζ => (h i ζ).2.1) (by decide))
    rw [t]
  · apply le_trans (v.moment hk hd bd i (fun _ => norm_nonneg _)
      (fun ζ => (h i ζ).2.2) (by decide))
    rw [t]
  · apply le_trans (v.moment hk hd bd i (fun _ => norm_nonneg _)
      (fun ζ => (h i ζ).2.1) (by decide))
    rw [s]
  · apply le_trans (v.moment hk hd bd i (fun _ => dist_nonneg)
      (fun ζ => (h i ζ).1) (by decide))
    rw [s]
  · apply le_trans (v.moment hk hd bd i (fun _ => norm_nonneg _)
      (fun ζ => (h i ζ).2.2) (by decide))
    rw [s]

end Voyage

/-! ## Voyage theorems -/

open Voyage

lemma exponential [Perron] (K : Set ℍ) (hK : IsCompact K) (B : ℝ) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
    ∀ k : ℝ, 1 ≤ k → ∀ τ ∈ K, ∀ {ι : Type} [Fintype ι] {x : ι → ℂ},
      (∀ i, ‖x i‖ ≤ B * √k) → ∀ {β R} (v : Voyage τ β k R x),
        circleMeasure.real v.hitᶜ ≤ Fintype.card ι * (A * exp (-c * R / √k)) := by
  obtain ⟨D,hd,b⟩ := basis_bound hK
  have w := wide hd
  exact ⟨_, _, by positivity, by positivity, fun k hk τ m _ _ _ hx _ _ v =>
    v.cost_bound hk hd (b τ m).1 hx⟩

public theorem uniformLatticeExcursions_holds [Sail] [Perron] : UniformLatticeExcursions where
  exists_voyage K hK := by
    obtain ⟨D,-,b⟩ := basis_bound hK
    filter_upwards [hole_small 2 D (by norm_num)] with k low
    intro τ m β ι _ x R
    exact depart ((mul_le_mul_of_nonneg_right (b τ m).2 (hole_pos _ _).le).trans_lt low)
  fair K hK D hD B := by
    obtain ⟨A,c,-,cp,e⟩ := exponential K hK B
    obtain ⟨d,hd,b⟩ := basis_bound hK
    obtain ⟨r,br⟩ := (hD.image continuous_norm).bddAbove
    let f := max d (max B r)
    have df : d ≤ f := le_max_left ..
    have hf := hd.trans df
    refine ⟨cost f,cost_one hf, ?_⟩
    intro k hk ι _ ε εp
    have t : Tendsto (fun R => Fintype.card ι * (A * exp (-c * R / √k))) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_exp_atBot.comp
        ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr cp)).atBot_div_const
          (by positivity : 0 < √k))).const_mul A |>.const_mul (Fintype.card ι : ℝ)
    filter_upwards [t.eventually (ge_mem_nhds εp)] with R low
    intro τ m β n x h v
    exact v.fair hk hf ((b τ m).1.trans df) ((b τ m).2.trans df)
      ((br (mem_image_of_mem _ n)).trans ((le_max_right B _).trans (le_max_right d _)))
      (fun i => (h i).trans (mul_le_mul_of_nonneg_right
        ((le_max_left B r).trans (le_max_right ..)) (sqrt_nonneg _)))
      ((e k hk τ m h v).trans low)

public theorem latticeExcursions_holds [UniformLatticeExcursions] [Sail] : LatticeExcursions where
  bay := Truncation.bay
  separate := Truncation.separate
  complete := assemble
  exists_voyage K h β := (UniformLatticeExcursions.exists_voyage K h).mono fun _ e τ m => e τ m β
  fair K h β B := by
    obtain ⟨d,hd,p⟩ := UniformLatticeExcursions.fair K h {β} isCompact_singleton B
    exact ⟨d,hd, fun k hk ι _ ε ep =>
      (p k hk (ι := ι) ε ep).mono fun _ g τ m => g τ m β rfl⟩
  exists_square k hk _ _ x R := by
    apply depart
    refine lt_of_le_of_lt (mul_le_of_le_one_left (hole_pos _ _).le basis_I) ?_
    rw [holeRadius,neg_mul,exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    linarith only [hk,add_one_le_exp (2*k)]

public theorem exitEstimate_holds [Perron] [Sail] [Brownian] [LatticeExcursions] [LatticeExitEstimate] :
    ExitEstimate :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

lemma fail_iff (v : Voyage τ β k R x) (ζ) :
    ζ ∉ v.hit ↔ ∃ i, v.last ζ i ∈ frontier (v.outer i) :=
  ⟨v.failure ζ, by
    rintro ⟨i,h⟩ g
    exact (v.trunc i).avoids _ h _ |>.not_ge (v.success ζ g i)⟩

lemma compare {R'} (v : Voyage τ β k R x) (w : Voyage τ β k R' x)
    (o : v.outer = w.outer) (d : EqOn v.ship w.ship 𝔻) :
    ∀ᵐ ζ ∂μ, v.last ζ = w.last ζ ∧
      (ζ ∈ v.hit ↔ ζ ∈ w.hit) ∧ v.knot ζ = w.knot ζ := by
  filter_upwards [v.trace.radial,w.trace.radial] with ζ h g
  have e : v.last ζ = w.last ζ := by
    refine tendsto_nhds_unique_of_eventuallyEq h g ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
    exact d (rings hr (by simp))
  have f : ζ ∈ v.hit ↔ ζ ∈ w.hit := by
    rw [← not_iff_not, fail_iff, fail_iff, o, e]
  refine ⟨e,f,?_⟩
  by_cases hit : ζ ∈ v.hit
  · funext i
    exact (v.trunc i).separate (v.last_mem ζ i) (v.success ζ hit i)
      (e.symm ▸ w.success ζ (f.mp hit) i)
  · rw [v.fail_zero ζ hit, w.fail_zero ζ (f.not.mp hit)]

open Wiener

public theorem jointExits_holds [Sail] [Brownian] : Fleet := by
  refine ⟨Brownian.exists_law, fun C B cp => ?_⟩
  obtain ⟨d,e,t,dp,ep,tp,tail⟩ := Brownian.tail C B cp
  refine ⟨d,e,t,dp,ep,tp,?_⟩
  intro k hk L l Ω op bd cv u s
  obtain ⟨bay,a⟩ := tail k hk L l Ω op bd cv u
  refine ⟨bay.isOpen,a,?_⟩
  intro ι _ x
  choose f b good m c using fun i => Sail.disk s bay (x i)
  obtain ⟨hol,tr,cen⟩ := wake (f := Function.swap f) (b := Function.swap b) good
  exact ⟨_,_,hol,tr,cen, fun i => ⟨good i, m i,
    fun n z => congrFun (c i n) z,
    fun hp => Brownian.exit_law bay (good i) hp⟩⟩

public theorem jointExitBounds_holds (fleet : Fleet) (ex : ExitEstimate)
    [UniformLatticeExcursions] [Perron] [Brownian] [Sail] [Archipelago] : Ledger where
  fleet := fleet
  estimates := ex
  uniform := inferInstance
  box := by
    rintro _ ⟨E,a,b,rfl⟩
    rw [show {v | ∀ i, v i ∈ Ioo (a i) (b i)} =
      Set.univ.pi (fun i => Ioo (a i) (b i)) by ext; simp]
    exact ⟨E.isOpenMap _ (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)),
      E.lipschitzWith.isBounded_image (Bornology.IsBounded.pi (fun _ => isBounded_Ioo _ _)),
      (convex_pi (fun _ _ => convex_Ioo ..)).linear_image E.toLinearMap⟩
  parallel := by
    rintro L _ ⟨a,n,rfl⟩
    exact ⟨L,a,fun i => a i+n,rfl⟩
  periods τ := ⟨basis τ,rfl⟩
  connected op bd hc _ _ rp safe := LatticeComplement.connected ⟨rp,op,bd,safe⟩ hc
  integrable v := v.powers
  near := by
    intro ι _ τ β k R x v
    refine ⟨fail_iff v,fun i n d => ?_⟩
    have outside : x i ∉ sound τ β k (v.outer i) := fun h => (h.2 n).not_ge d
    refine ⟨outside,?_⟩
    filter_upwards [(v.exc i).outside outside] with ζ l
    exact ⟨l, fun h => (v.trunc i).separate (v.last_mem ζ i) (v.success ζ h i) (l.symm ▸ d)⟩
  cost := exponential
  iff_exit := by
    intro s hs z f b tr hol cen P hp
    refine ⟨fun e => Brownian.exit_law hs e hp,fun eq => ?_⟩
    have m := (radial_meas hol.continuousOn tr.radial).aemeasurable
    refine ⟨tr,hol,cen,m,fun z => eq ▸ Brownian.harmonic hs.isOpen hs.bounded z hp,
      fun hz => ?_⟩
    obtain ⟨_,_,e,-⟩ := Sail.disk s hs z
    apply (ae_map_iff m (measurableSet_singleton z)).mp
    rw [← eq,Brownian.exit_law hs e hp]
    apply (ae_map_iff e.measurable (measurableSet_singleton z)).mpr
    exact e.outside hz
  same := compare

open CuspComparison

public theorem diskCostEstimate_holds [LatticeExcursions] : DiskCostEstimate := by
  exact long_brief

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
