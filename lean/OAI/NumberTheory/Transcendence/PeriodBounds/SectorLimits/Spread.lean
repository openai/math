module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.Edge
import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.TemplateBounds
import OAI.NumberTheory.Transcendence.Shared.PadicSpread
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.RationalMatching
import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.Spread

/-!
## Fit a spread

Lower bound on template heat. As also in PeriodRelations (notably
Schanuel.VolumeComparison) and IteratedPeriods, move portLayout legs against a hub leg.
Here apply the single-column scored bridge lemma (Splice).
Pass to the volume limit; pay for the constant-factor slack.

`fit`: modified from `VolumeComparison.ThermalPrices.Spread`, to allow
the other hub direction too (later consolidated).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

open ExactCosts EmbeddingLaw Arith MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped ProbabilityTheory
attribute [local instance] Arith.primes_fact

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {S : Set RPlace}

open FlagTests OAI.NumberTheory.Transcendence.PadicSchanuel

variable {X : Type} [Fintype X] [Nonempty X]
variable {v : RPlace} {t : ℝ}
variable {g : Gen X} {s : g.portLayout.port → ℝ}

open Fintype (card)

abbrev back (g : Gen X) (side : Side) (h a : ℝ) :=
  (g.portLayout.scene (side.hub (h+2*a)) X).map (· + -side.hub a)

omit [Nonempty X] in
lemma fit (g : Gen X) (side : Side) (h : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Spread (g.portLayout.scene (side.hub h) X) (back g side h a) a (card g.portLayout.port) := by
  exact VolumeComparison.scene_spread g.portLayout X g.surj.card_le side h ha

variable (ext : LocalWeights.NonarchimedeanPriceExtension) (D : Roof K S)
  (hg : InMat ⊥ g.mat) (hs : IsScore g.portLayout.net s)
  (hn : eu (vec g.mat) ^ 2 ≤ 2 * card X)
  (hi : ∀ i j, IsIntegral ℤ (g.mat i j))
  (side : Side) (hv : v ∈ S) (ht : 0 < t)

include hi in
omit [Nonempty X] [Fintype X] in
private lemma steady {w : RPlace} (hw : w ≠ none) (q : ℚ) (i j)
    (h : g.mat i j = q) : ‖(q : completedAt w)‖ ≤ 1 := by
  have iq : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom (Rat.castHom ℂ).injective).mp
      (show IsIntegral ℤ (q : ℂ) from h ▸ hi i j)
  cases w
  · exact (hw rfl).elim
  · have hx (F : Type) [NormedField F] [CharZero F] [IsUltrametricDist F] : ‖(q : F)‖ ≤ 1 :=
      norm_le_one_of_integral (iq.map (Rat.castHom F).toIntAlgHom)
    exact hx _

include hg hn hi

include ht in
private lemma residue (v : RPlace) :
    t * (∑' w, if w = v then 0 else tailFee w (Rat.castHom K ∘ rationalTensor g)) +
      halfstep v t * Real.log (card X) ≤
        t/2 * Real.log (card X) + t/2 * Real.log 2 := by
  rw [(summable_tailFee_else _ v).tsum_eq_add_tsum_ite none]
  have eq (w) :
      tailFee w (Rat.castHom K ∘ rationalTensor g) =
      Real.log (size w (Rat.castHom _ ∘ rationalTensor g)) := by
    simp [tailFee, Function.comp_def]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_of_nonpos_right (tsum_nonpos fun w => ?_)) ht.le) le_rfl) ?_
  · split
    · exact le_rfl
    rename_i hw
    split
    · exact le_rfl
    rw [eq, size_norm hw]
    exact Real.log_nonpos (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        steady hi hw _ i.1 i.2 (congrFun (deposited hg) i).symm)
  · rw [eq, halfstep]
    split
    · rename_i e
      rw [ite_eq_left e.symm,mul_zero,zero_add]
      exact le_add_of_nonneg_right (by positivity)
    · rename_i ne
      rw [ite_eq_right (Ne.symm ne), zero_mul, add_zero,
        show Rat.castHom (completedAt none) ∘ rationalTensor g = vec g.mat from deposited hg]
      refine (mul_le_mul_of_nonneg_left (half_room (eu_pos g.vec_ne) (by positivity) hn)
        ht.le).trans ?_
      apply le_of_eq; ring

def ash (D : Roof K S) (g : Gen X) (s : g.portLayout.port → ℝ) (side : Side) (h : ℝ) :=
  fee D.bench.z (g.portLayout.scene (side.hub h) X) (vec g.mat) (fun i => s i.2)
    - h * Real.log (card X)

include ext hs

private lemma floatAt (h : ℝ) :
    Integrable (fun z => heatAt g s side z.2 h) ((D.sheet t ht).joint v hv) := by
  obtain ⟨C,b⟩ := (lantern ext hg hs).bounded side v t
  apply Integrable.of_bound ((measurable_heatAt ext hg hs side _).comp measurable_snd).aestronglyMeasurable
    (max C (ash D g s side h + t/2 * Real.log 2))
  filter_upwards [joint_cool D ht hv] with z hp
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · refine le_trans (neg_le_neg (le_max_left ..)) ((abs_le.mp (b z.2)).1.trans ?_)
    have k := heat_launch ext hg hs side z.2
    exact le_of_tendsto k.2 ((eventually_ge_atTop h).mono fun _ he => k.1 he)
  · apply le_max_of_le_right
    by_cases w : v = none
    · subst v; exact cap_arch hg hs D side hn hp h
    · exact le_trans (cap_flat ext hg hs D side w (steady hi w) hp h)
        (le_add_of_nonneg_right (by positivity))

def logDimensionRatio (g : Gen X) := Real.log (card g.portLayout.port) - Real.log (card X)

def rateTax (g : Gen X) (a t : ℝ) :=
  t/2 * Real.log 2 + Real.log 2 / (2*a) * t^2 * Real.log (card g.portLayout.port)

def basket (v : RPlace) := ({dyadic,none,v} : Finset RPlace).card

omit hg hs ext hn hi in
lemma rows_fit (g : Gen X) : Real.log (card X) ≤ Real.log (card g.portLayout.port) :=
  Real.log_le_log (by positivity) (by exact_mod_cast g.surj.card_le)

private lemma receipt (h : ℝ) {a : ℝ} (ha : 0 < a) :
    ash D g s side h -
      basket v * (ash D g s side h - ash D g s side (h+2*a) + 2*a * logDimensionRatio g) -
      rateTax g a t ≤ ∫ z, heatAt g s side z.2 h ∂((D.sheet t ht).joint v hv) := by
  let val := Rat.castHom K ∘ rationalTensor g
  let L := g.portLayout.scene (side.hub h) X
  let μ := (D.sheet t ht).joint v hv
  have hc (w) := g.portLayout.score_scene hs (side.hub w) X
  have eq : D.bench.incl ∘ val = vec g.mat := by
    rw [← deposited hg]; exact funext fun i => map_ratCast ..
  let offset := (h + halfstep v t) * Real.log (card X)
  refine (fun buy => ?_) (Sheet.Bridge.lend (D.bridge t ht) ht
    (show val ≠ 0 from (cast_ne _).mpr (deposited_ne hg)) (hc h) ha Fintype.card_pos
    (fit g side h ha.le) v hv
    (a := (∫ z, heatAt g s side z.2 h ∂μ) + offset) ?_)
  · have shift := Conic.fee_translate D.bench.conic (hc (h+2*a))
      (vec g.mat) id (-side.hub a)
    rw [Layout.map_id] at shift
    rw [eq, back] at buy
    simp only [id_eq] at shift
    rw [shift] at buy
    unfold ash basket logDimensionRatio rateTax
    unfold val offset μ at buy
    linear_combination buy + residue (K := K) hg hn hi ht v + t/2 * rows_fit g
  intro n np q hq
  have k : Integrable (fun z => heatAt g s side z.2 h) μ := floatAt ext D hg hs hn hi side hv ht h
  have zf : Integrable (fun z => z.2.log (L.pow n) (z.1 ∘ piece q val)) μ :=
    integrable_draw _ (Warm.continuous_log _) measurable_fst measurable_snd
  have test (z : (K →+* completedAt v) × Warm v t) :
      z.2.log (L.pow n) (z.1 ∘ piece q val) + total (fun i => s i.2) n (sample q)
        ≤ n * (heatAt g s side z.2 h + offset) := by
    have ne : z.1 ∘ piece q val ≠ 0 := (cast_ne _).mpr hq
    have eqv : z.1 ∘ val = (Rat.castHom _ ∘ rationalTensor g) := funext fun _ => map_ratCast ..
    rw [piece_map, eqv] at ne ⊢
    unfold heatAt offset
    rw [sub_add_cancel]
    exact (bid_test ext z.2
      ((cast_ne (Rat.castHom (completedAt v))).mpr (deposited_ne hg)) (hc h) _).mp le_rfl _ np q ne
  have b := integral_mono (zf.add (integrable_const _)) ((k.add
    (integrable_const _)).const_mul (n:ℝ)) test
  simpa only [Pi.add_apply, integral_add zf (integrable_const _), integral_const_mul,
    integral_add k (integrable_const _), integral_const, probReal_univ, one_smul] using! b

private lemma cleared {a : ℝ} (ha : 0 < a) :
    g.coldVolume D.bench.z side s - basket v * (2*a * logDimensionRatio g) - rateTax g a t ≤
      ∫ z, heat g s side z.2 ∂((D.sheet t ht).joint v hv) := by
  have k : Integrable (fun z => heat g s side z.2) ((D.sheet t ht).joint v hv) := by
    obtain ⟨C,b⟩ := (lantern ext hg hs).bounded side v t
    exact .of_bound (((lantern ext hg hs).measurable side v t).comp measurable_snd).aestronglyMeasurable
      C (.of_forall fun z => by rw [Real.norm_eq_abs]; exact b _)
  have ashlim : Tendsto (ash D g s side) atTop (𝓝 (g.coldVolume D.bench.z side s)) :=
    g.tendsto_coldVolume D.bench.tight hs side
  have base : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have c := ashlim.comp base
  have lim := integral_tendsto_of_tendsto_of_antitone
    (fun n : ℕ => floatAt ext D hg hs hn hi side hv ht n) k
    (.of_forall fun z => (heat_launch ext hg hs side z.2).1.comp_monotone Nat.mono_cast)
    (.of_forall fun z => (heat_launch ext hg hs side z.2).2.comp base)
  have loss := ((c.sub (ashlim.comp (tendsto_atTop_add_const_right _ (2*a) base))).add_const
      (2*a * logDimensionRatio g)).const_mul (basket v : ℝ)
  rw [sub_self, zero_add] at loss
  exact le_of_tendsto_of_tendsto' ((c.sub loss).sub_const _) lim
    (fun n => receipt ext D hg hs hn hi side hv ht n ha)

omit hg hs ext hn hi in
include ht in
private lemma losses (v : RPlace) {a : ℝ} (ha : 0 < a)
    (hc : card g.portLayout.port ≤ 2 * card X) :
    basket v * (2*(a+t) * logDimensionRatio g) + rateTax g (a+t) t ≤
      8*(a+t) + t^2 * Real.log (card X) / a := by
  have hk : basket v ≤ 3 :=
    (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
  have hx : 0 ≤ Real.log (card X) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := X))
  have hl : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 from zero_lt_two)
  have hb : Real.log (card g.portLayout.port) ≤ 1 + Real.log (card X) := by
    refine le_trans ?_ (add_le_add hl le_rfl)
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hc)
  have ho : logDimensionRatio g ≤ 1 := sub_le_iff_le_add.mpr hb
  have ho0 : 0 ≤ logDimensionRatio g := sub_nonneg.mpr (rows_fit g)
  have hn : 0 ≤ Real.log (card g.portLayout.port) := hx.trans (rows_fit g)
  unfold rateTax
  calc
    _ ≤ 3 * (2*(a+t) * 1) + (t/2 * 1 +
        1 / (2*(a+t)) * t^2 * (1 + Real.log (card X))) := by
      have hkr : (basket v : ℝ) ≤ 3 := by exact_mod_cast hk
      gcongr
    _ = (6 * (a+t) + t/2 + t^2 / (2*(a+t))) +
        t^2 * Real.log (card X) / (2*(a+t)) := by ring
    _ ≤ _ := by
      have k : t^2 / (2*(a+t)) ≤ t/2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [mul_nonneg ht.le ha.le]
      exact add_le_add (by linarith only [ha,ht,k])
        (div_le_div_of_nonneg_left (by positivity) ha (by linarith only [ha,ht]))

omit hn hi

theorem lit (ic : SectorLimitLaws) : ArithmeticEdge D g s where
  simultaneous := focusing hg hs D ic
  upper_arch hn side _ _ hp :=
    le_of_tendsto_of_tendsto' (heat_launch ext hg hs _ _).2
      ((g.tendsto_coldVolume D.bench.tight hs side).add_const _)
      (cap_arch hg hs D side hn hp)
  upper_finite w hn side _ _ hp :=
    le_of_tendsto_of_tendsto' (heat_launch ext hg hs _ _).2
      (g.tendsto_coldVolume D.bench.tight hs side)
      (cap_flat ext hg hs D side w hn hp)
  lower hn hi hc side v hv _ _ ha ht := by
    apply le_trans _ (cleared ext D hg hs hn hi side hv ht (add_pos ha ht))
    rw [sub_sub, sub_sub]
    exact sub_le_sub le_rfl (losses ht v ha hc)

omit hg hs

public theorem FiniteEdge.of_prerequisites (ic : SectorLimitLaws) : FiniteEdge := by
  refine ⟨ic, fun _ hg _ hs => lantern ext hg hs, ?_⟩
  intro K _ _ _ S D X _ _ g hg s hs
  exact lit ext D hg hs ic

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
