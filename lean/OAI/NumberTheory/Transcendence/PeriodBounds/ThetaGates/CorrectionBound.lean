module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ElementaryPatching
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.HitStability
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PhaseDecoding

/-!
# Closing the bill

Thermal surgery factors supplied in budget at centers, hits and
failures. Assembly for MatrixPatching and ThetaModification.

Given UniformLatticeExcursions the input prices are:
* average-square controls at center, including for log proximity
  to singularities
* fourth moments on voyage rims
* small probability of whole-list failure

Cf. Radio for the analogous payment for GPS. Here also using Ledger's
integrability field.
-/

noncomputable section

open Metric Set Filter MeasureTheory Real
open scoped UpperHalfPlane Matrix Matrix.Norms.Elementwise Topology BigOperators

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.NumberTheory.Transcendence.Schanuel CuspComparison

local notation "𝔻" => ball (0:ℂ) 1

namespace Level
variable {τ : ℍ} {β : Plane ℝ} {l : Level} {b : Frame} {w : l.Half}
variable {A D T S k R C H : ℝ}

lemma starts_eq (l : Level) (τ b w) :
    l.basket (l.old τ w) (l.starts b τ) = l.gate b w τ := by
  funext f
  simp only [basket,starts,old_Z,gate]

lemma starts_far (l : Level) (τ b f) : l.starts b τ f ∉ seeds τ :=
  (halfGap_pos ..).mp ((exp_pos _).trans_le (l.wet_le b f))

lemma calm_starts (c : Calm τ T) (l : Level) (b f) : ‖l.starts b τ f‖ ≤ T :=
  l.starts_norm b ((basis τ).toContinuousLinearMap.opNorm_le_bound c.nonneg
    (fun x => by simpa [Z_zero,basis_apply] using c.Z_le x 0)) f

lemma pressure_mono (hk : 1 ≤ k) (a : A ≤ S) (ζ : l.F → ℂ) :
    l.pressure τ ζ k A ≤ l.pressure τ ζ k S := by unfold pressure; gcongr

def fold (T S : ℝ) := S + S*(2*(1 + T^2 + T + √(sea 2)))

lemma pressure_start (c : Calm τ T) (l : Level) (b) (hk : 1 ≤ k) (hs : 1 ≤ S) :
    l.pressure τ (l.starts b τ) k S ≤ fold T S := by
  have := c.nonneg
  unfold pressure fold
  refine add_le_add le_rfl ((div_le_self (by positivity) hk).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨by positivity,?_⟩) (by positivity)))
  refine le_trans ?_ (bank_sq (l.wet_moment b 2) (by positivity))
  refine Finset.expect_le_expect (fun f _ => pow_le_pow_left₀ (load_pos ..).le ?_ 2)
  rw [load_eq,cloth, add_assoc (1 + T^2)]
  gcongr
  · exact calm_starts c l b f
  · exact c.strain_halfGap (abs_nonneg _) (l.wet_le b f)

lemma towel_nn (ζ : l.F → ℂ) : 0 ≤ l.rootMeanCost ζ := sqrt_nonneg _

lemma pressure_hit (hk : 1 ≤ k) (hs : 1 ≤ S) {ζ : l.F → ℂ}
    (h : ∀ f, strain τ (ζ f) ≤ S) :
    l.pressure τ ζ k S ≤ S + (S * (1+S)) * (l.rootMeanCost ζ / k) := by
  rw [pressure, rootMeanCost,mul_assoc,mul_div_assoc',mul_div_assoc']
  gcongr
  rw [← sqrt_sq (show 0 ≤ 1+S by positivity), ← sqrt_mul (by positivity), Finset.mul_expect]
  refine sqrt_le_sqrt (Finset.expect_le_expect fun f _ => ?_)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (load_pos ..).le ?_ 2
  rw [load_eq]
  nlinarith [h f, cloth_one (ζ f)]

variable {v : Voyage τ β k R (l.starts b τ)}

/-- RMS budget based on fourth moments. -/
lemma stack (ledger : Ledger) (hk : 1 ≤ k) {ε} (h : Fair v H ε) :
    Budget (fun z => l.rootMeanCost (v.last z) / k) (1 + max 0 (2*(1+H))) := by
  have k2 : 1 ≤ k^2 := one_le_pow₀ hk
  have tall : Budget (fun z => l.rootMeanCost (v.last z)^2) (2*(1+H) * k^2) := by
    simp_rw [rootMeanCost, sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
    refine budget_expect_const fun f => ?_
    rw [mul_assoc,add_mul,one_mul]
    refine (((Budget.const _).add
      (Budget.of_integral (ledger.integrable v f 4).2.1 (h.last_fourth f))).mul (by norm_num)).mono
      fun z => ?_
    rw [cloth, show 4 = 2*2 by rfl, pow_mul]
    refine add_sq_le.trans ?_
    rw [one_pow]; gcongr
  rw [← mul_one (max _ _)]
  refine ((Budget.const _).add
    (rate_packet k2 ((div_self (by positivity)).le) tall)).mono fun z => ?_
  rw [← div_pow]
  nlinarith

def logarithmicScale (l : Level) := √(log l.M)

lemma scare_nn (l : Level) : 0 ≤ l.logarithmicScale := sqrt_nonneg _

def reserve (S H : ℝ) := S + S * (1+S) * (1 + max 0 (2*(1+H))) + 1

/-- Allocate price for hits and also for failure. -/
lemma downpayment (ledger : Ledger) (hk : 1 ≤ k)
    (h : Fair v H (1 + l.logarithmicScale)⁻¹)
    (hs : 1 ≤ S) (budget : reserve S H ≤ C) :
    ∃ p, Integrable p OAI.Analysis.Harmonic.circleMeasure ∧ (∫ z, p z ∂OAI.Analysis.Harmonic.circleMeasure) ≤ C ∧
      ∀ z, S ≤ p z ∧
        S + S * (1+S) * (l.rootMeanCost (v.last z) / k) ≤ p z ∧
        (z ∉ v.hit → l.logarithmicScale ≤ p z) := by
  have := l.scare_nn
  obtain ⟨p,i,r,m⟩ :=
    (((Budget.const _).add ((stack ledger hk h).mul (by positivity))).add
      ((Budget.event v.hit_meas.compl h.cost l.scare_nn).weaken
        (by rw [inv_mul_le_iff₀ (by positivity)]; simp))).weaken budget
  refine ⟨p,i,r,fun z => ?_⟩
  have := towel_nn (v.last z)
  have a := (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => l.scare_nn) _)).trans (m z)
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans a, a, fun n => ?_⟩
  have g := m z
  dsimp only at g
  rw [indicator_of_mem (show z ∈ v.hitᶜ from n)] at g
  exact (le_add_of_nonneg_left (by positivity)).trans g

variable {L : List l.Stitch} {F : Cell → ℕ → ℂ → ℂ} {G : l.A → ℂ → Mat Bool}

lemma Patched.basket_diff (g : Patched τ w L F G) : Differentiable ℂ (l.basket G) := by
  have d : Differentiable ℂ (fun z => l.wave * ctrl (fun p => G p z)) := fun z =>
    OAI.Analysis.DifferentiableAt.matrix_mul (differentiableAt_const _)
      (ctrl_diff (differentiableAt_pi.mpr fun p => g.entire p z))
  exact differentiable_pi.mpr (fun f => d.comp (differentiable_apply f))

lemma Patched.over (g : Patched τ w L F G) (v : Voyage τ β k R (l.starts b τ)) :
    let u := l.basket G ∘ v.ship
    let a := l.basket G ∘ v.last
    DifferentiableOn ℂ u 𝔻 ∧ Trace u a ∧
    ∃ s, IsCompact s ∧ MapsTo u 𝔻 s ∧ range a ⊆ s ∧ ∀ x ∈ s, IsUnit x := by
  intro u a
  have c := g.basket_diff.continuous
  let s := l.basket G '' closure (v.ship '' 𝔻 ∪ range v.last)
  have k' : IsCompact s :=
    (v.trace.bounded.union v.last_bounded).isCompact_closure.image c
  have m : MapsTo u 𝔻 s := fun z d => ⟨_, subset_closure (.inl ⟨z,d,rfl⟩),rfl⟩
  refine ⟨g.basket_diff.comp_differentiableOn v.holo,
    ⟨k'.isBounded.subset m.image_subset,
      v.trace.radial.mono (fun _ r => c.continuousAt.tendsto.comp r)⟩, s,k',m,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact ⟨_,subset_closure (.inr (mem_range_self z)),rfl⟩
  · rintro _ ⟨_,_,rfl⟩
    exact basket_unit (fun _ _ => g.unit ..)

lemma settle
    (ledger : Ledger)
    (hv : Fair v H (1+l.logarithmicScale)⁻¹)
    (hk : 1 ≤ k) (d : 1 ≤ D)
    (h : Patch τ w D L F) (g : Patched τ w L F G)
    (c : Calm τ T) (tie : Tie τ β S)
    (t1 : A ≤ S) (t2 : 6*T ≤ S) (t3 : 2*D+4 ≤ S) (t4 : strap T D ≤ S)
    (b1 : S + S ≤ C) (b2 : reserve S H ≤ C) (b3 : fold T S ≤ C)
    (r : holeRadius 2 k < C⁻¹) :
    let u := l.basket G ∘ v.ship
    let a := l.basket G ∘ v.last
    ∃ s p,
      l.basket G (l.starts b τ) = u 0 ∧
      l.pressure τ (l.starts b τ) k A ≤ C ∧
      (∀ z ∈ v.hit, l.pressure τ (v.last z) k A ≤ p z) ∧
      DifferentiableOn ℂ u 𝔻 ∧ Trace u a ∧
      IsCompact s ∧ MapsTo u 𝔻 s ∧ range a ⊆ s ∧ (∀ x ∈ s, IsUnit x) ∧
      Integrable p OAI.Analysis.Harmonic.circleMeasure ∧ (∫ z, p z ∂OAI.Analysis.Harmonic.circleMeasure) ≤ C ∧
      l.Morph k C C (l.gate b w τ) (u 0) ∧
      ∀ z, l.Morph k C (p z) (l.slide (v.knot z)) (a z) := by
  intro u a
  have hs := tie.one
  have sc : S ≤ C := (le_add_of_nonneg_right (zero_le_one.trans hs)).trans b1
  have rad : holeRadius 2 k < S⁻¹ := r.trans_le (by gcongr)
  obtain ⟨p,i,m,q⟩ := downpayment ledger hk hv hs b2
  obtain ⟨du,tr,s,x,y,e,j⟩ := g.over v
  have ps := (pressure_start c l b hk hs).trans b3
  have cent : l.basket G (l.starts b τ) = u 0 := congrArg _ v.center.symm
  have paid z (hit : z ∈ v.hit) : l.pressure τ (v.last z) k S ≤ p z :=
    (pressure_hit hk hs (fun f => (tie.tight ((v.success z hit f).trans rad.le)).2)).trans (q z).2.1
  refine ⟨s,p,cent,(pressure_mono hk t1 _).trans ps,
    fun z hit => (pressure_mono hk t1 _).trans (paid z hit),du,tr,x,y,e,j,i,m,?_,fun z => ?_⟩
  · rw [← cent, ← starts_eq]
    exact (tags h g d c (l.starts_far τ b) t2 t3 hk).morph.mono hk hs sc ps r
  · by_cases hit : z ∈ v.hit
    · obtain ⟨-,-,ms,far⟩ := (tie.fringe w).success _ _ k hk rad (v.success z hit)
      exact ms.combine (tags h g d c far t2 t3 hk).morph hk hs hs b1 (q z).1 (paid z hit) r
    · rw [v.fail_zero z hit]
      refine failure c d h g hk (hs.trans sc) (hs.trans (q z).1) ((q z).2.2 hit)
        (le_trans (le_add_of_nonneg_left (zero_le_one.trans hs) |>.trans' ?_) (q z).2.1)
      have := towel_nn (v.last z)
      rw [mul_div_assoc]
      gcongr
      exact t4.trans (le_mul_of_one_le_right (by positivity) (by simpa using zero_le_one.trans hs))

end Level

open Level

public theorem correctionBound_holds : Buttons := buttons
public theorem unitaryFactorizations_holds : UnitaryFactorizations := stitches

public theorem uniformMatrixPatching_holds (ledger : Ledger) : UniformMatrixPatching where
  stand := stand
  fringe K hK B hB h := by
    obtain ⟨S,g,t⟩ := (ties K hK B hB h).exists
    have o : 1 ≤ S := by linarith
    exact ⟨S,o,soon o,fun τ m β n _ w => ⟨(t τ m β n).fringe w⟩⟩
  translate l τ w ζ n := by
    funext f
    rw [basket,Pi.mul_apply,basket,slide, ← mul_assoc,wave_translate,
      ctrl_diagonal,mul_assoc,ctrl_mul]
    simp only [old_shift]
  starts l τ b w := ⟨l.starts_eq τ b w,l.starts_far τ b⟩
  usage K hK B hB h D hD A _ := by
    obtain ⟨T,o,c⟩ := calm hK
    obtain ⟨S,t1,t2,t3,t4,g,t⟩ := ((eventually_ge_atTop A).and
      ((eventually_ge_atTop (6*T)).and ((eventually_ge_atTop (2*D+4)).and
        ((eventually_ge_atTop (strap T D)).and (ties K hK B hB h))))).exists
    have := ledger.uniform
    obtain ⟨H,-,fair⟩ := UniformLatticeExcursions.fair K hK B hB T
    obtain ⟨C,p,b1,b2,b3⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (S+S)).and
      ((eventually_ge_atTop (reserve S H)).and (eventually_ge_atTop (fold T S))))).exists
    refine ⟨C,p, ?_⟩
    filter_upwards [eventually_ge_atTop 1,soon p] with k hk r l
    have := l.scare_nn
    filter_upwards [fair k hk (ι := l.F) (1+l.logarithmicScale)⁻¹ (by positivity)]
      with R hR τ m β n b w L F G hpatch gpatch v
    exact settle ledger (hR τ m β n _ (fun f => (calm_starts (c τ m) l b f).trans
      (le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr hk))) v)
      hk hD hpatch gpatch (c τ m) (t τ m β n) t1 t2 t3 t4 b1 b2 b3 r

public theorem matrixPatching_holds (x : Buttons) (y : UnitaryFactorizations) (z : UniformMatrixPatching) : MatrixPatching :=
  ⟨x,y,z⟩

public theorem uniformThetaModification_holds (witness : MatrixPatching) : UniformThetaModification where
  ready K hK B hB h := by
    let := witness.1
    let := witness.2.1
    let := witness.2.2
    obtain ⟨D,hD,buttons⟩ := Buttons.explicit K hK
    obtain ⟨C,hC,use⟩ := UniformMatrixPatching.usage K hK B hB h D (by linarith) 1 le_rfl
    refine ⟨C,hC,?_⟩
    filter_upwards [use] with k hk l
    filter_upwards [hk l] with R hR τ m β n b w v
    obtain ⟨V,dy⟩ := UnitaryFactorizations.dyable τ l w
    choose F sel _ using buttons τ m
    obtain ⟨ds,palette⟩ := UnitaryFactorizations.elementary
    obtain ⟨-,-,h⟩ := UnitaryFactorizations.patch dy palette hD
    have p := h (fun a _ => F a) (fun s _ => sel s.cell)
    obtain ⟨G,g⟩ := UnitaryFactorizations.works p
    obtain ⟨s,q,-,-,-,u,tr,r⟩ := hR τ m β n b p g v
    exact ⟨_,_,s,q,u,tr,r⟩

public theorem thetaModification_holds [UniformThetaModification] : ThetaModification where
  ready K hK β h := by
    obtain ⟨C,hC,u⟩ := UniformThetaModification.ready K hK {β} isCompact_singleton (by simpa using h)
    refine ⟨C,hC,u.mono fun _ v l => (v l).mono fun _ w τ m => w τ m β rfl⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
