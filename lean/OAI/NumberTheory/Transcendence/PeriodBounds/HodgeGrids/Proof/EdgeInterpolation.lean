module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.BoundaryComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.SignedEdges
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceBounds

/-!
# Interpolation along graph edges

Restriction on a retained interval commutes with W-centering for
this data. Thus signs pass to restricted disks. Pair the restricted
edges with disks hitting coincidence parameters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid.Coincidence

open Filter Metric LimitStates OAI.NumberTheory.Transcendence.Schanuel.CAT

lemma moderate {z : ℂ} {R : ℝ} (hR : 0 ≤ R) (hz : ‖z‖ ≤ Real.exp R) :
    StateSpace.Moderate R (upper z) := by
  have bound (w : ℂ) (hw : ‖w‖ ≤ Real.exp R) : ∀ i j, ‖upper w i j‖ ≤ Real.exp R := by
    rintro (_|_) (_|_) <;> simp [upper, hR, hw, Real.exp_nonneg]
  exact ⟨Vec.vet_upper z, bound z hz, by rw [Vec.upper_inv]; exact bound (-z) (by simpa)⟩

variable {α : Type}

/-- A uniformly bounded family of test disks. -/
structure Vane (positive : Bool) (v : α → ℂ) where
  f : α → ℂ → ℂ
  base i : f i 0 = v i
  disc i : Disc positive (f i)
  maps : ∃ R, 0 < R ∧ ∀ i, Set.MapsTo (f i) (closedBall 0 1) (closedBall 0 R)

namespace Vane

variable {positive : Bool} {v : α → ℂ}

def sample (p : Vane positive v) (ζ : α → Circle) : α → ℂ :=
  fun i => p.f i (ζ i)

lemma bound (p : Vane positive v) :
    ∃ R, 0 < R ∧ ∀ i (z : Circle), ‖p.f i z‖ ≤ R := by
  obtain ⟨R,hR,m⟩ := p.maps
  exact ⟨R,hR,fun i z => mem_closedBall_zero_iff.mp (m i (sphere_subset_closedBall z.prop))⟩

lemma bounded (p : Vane positive v) (U : Ultrafilter α) (ζ) : Bounded U (p.sample ζ) := by
  obtain ⟨R,-,h⟩ := p.bound
  exact ⟨R, .of_forall fun i => h i (ζ i)⟩

variable [Digit] [FullBandLaws] {B : Batch α} [B.VanishingBatch] {t : Therm}

open FullBand.CalibrationTest

lemma localize {A : Arena} [A.FlagInterpolation] [A.Fold]
    {x y : ComplexState A t Unit} (loc : (pair x y).Localized) {R : ℝ} (hR : 0 < R) :
    ∃ b, ∀ z : ℂ, ‖z‖ ≤ R → (x.graphValue y z).Close b 1 := by
  obtain ⟨s,hs⟩ := loc
  obtain ⟨r,hr⟩ := StateSpace.wire_close (ι := Bool) t.width s R
  refine ⟨r, fun z h => hr le_rfl hs (g := upper z) ?_⟩
  rw [max_self, mul_one]
  exact moderate hR.le (h.trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp R)))

def loop (p : Vane positive v) (x y : ComplexBandFamily B t Unit) : Loops B t (Bool × Bool) :=
  fun i => ⟨_, (StateSpace.continuous_graphValue (x i) (y i)).comp (p.disc i).circle⟩

variable (p : Vane positive v) (x y : ComplexBandFamily B t Unit)

def sea : Family B t (Bool × Bool) (fun _ => Circle) :=
  fun i => p.loop x y i

variable {a b : ComplexBand B t Unit} {x y}

section
variable (hx : x.Shows a) (hy : y.Shows b)
include hx hy

lemma sample_sea (ζ) :
    (FullBand.CalibrationTest.sample (p.sea x y) ζ).Shows (a.graph b (p.sample ζ)) :=
  hx.graph hy (p.sample ζ)

lemma good : (disk B t _).Good (p.sea x y) where
  live ζ := (p.sample_sea hx hy ζ).live
  nice := by
    obtain ⟨R,hR,h⟩ := p.bound
    filter_upwards [(hx.asPair hy).live.localized] with i loc
    obtain ⟨r,hr⟩ := localize loc hR
    exact ⟨(p.loop x y i).continuous, r, 1, fun z => hr _ (h i z)⟩

lemma interp [FullBand.DiskLaw] (sgn : a.Signed positive b) :
    (a.graph b v).sq ((disk B t _).center (p.sea x y)).obj = 0 := by
  apply le_antisymm _ (FullBand.sq_nonneg ..)
  rw [← (hx.graph hy v).sq ((FullBand.diskWorks B t _).live (p.good hx hy)).shows,
    ← trim_zero tendsto_const_nhds]
  apply trim_le_iff.mpr
  obtain ⟨R,hR,m⟩ := p.maps
  intro ε hε
  filter_upwards [(hx.signed hy _).mp sgn R hR _ (half_pos hε)] with i hi
  obtain ⟨u,h,le⟩ := hi (p.f i) (p.disc i) (m i)
  have e : u = p.loop x y i := ContinuousMap.ext h
  rw [e, p.base, ← disk_ring] at le
  exact le.trans_lt (by simpa using half_lt_self hε)

end

abbrev region (J : α → Region) (i : α) : DigitBand (Bool × Bool) := (J i).all _

abbrev Zone (J : α → Region) (i : α) := Labels (region J i)

open scoped Alphabet

abbrev Tests (B : Batch α) (J : α → Region) :=
  ∀ i, C(Circle, B.arena i (Zone J i))

variable {s : Bool} {J : α → Region}

lemma retained (r : a.Resolved b J) :
    (a.twins a).Resolved (b.twins b) J :=
  FullBand.Resolved.cfamily (by rintro (_|_) <;> exact r)

lemma center (ledger : FullBand.Ledger.{0}) (ray : Ray s a b)
    (sgn : (cold s a b).Signed positive (hot s a b)) (r : a.Resolved b J)
    (hx : x.Shows (cold s a b)) (hy : y.Shows (hot s a b)) :
    let u := p.loop x y
    ∃ mean : ComplexBand B t Bool,
      BandFamily.Shows (fun i => wCenter (u i)) mean ∧
      Raw.Shows (fun i => wCenter (onRibbon (u i) (region J i))) (mean.onBand J) ∧
      ((curve s a b v).onBand J).sq (mean.onBand J) = 0 := by
  have := ledger.disk
  refine ⟨((disk B t _).center (p.sea x y)).obj, ?_, ?_, ?_⟩
  · rw [← disk_center (p.loop x y)]
    exact ((FullBand.diskWorks B t _).live (p.good hx hy)).shows
  · rw [← disk_listenOn (p.loop x y)]
    apply (FullBand.diskWorks B t _).listenOn (p.good hx hy) _ (retained (Ray.align r s))
    intro ζ
    rw [(p.sample_sea hx hy ζ).eq]
    exact ray.within ledger (p.bounded _ _)
  · exact le_antisymm ((FullBand.onBand_sq_le ..).trans_eq (p.interp hx hy sgn))
      (Obj.sq_ge_zero ..)

lemma Centered (ledger : FullBand.Ledger.{0}) (ray : Ray s a b)
    (sgn : (cold s a b).Signed positive (hot s a b)) (r : a.Resolved b J) :
    ∃ (u : Tests B J) (mean : Obj B (Zone J)),
      Raw.Shows (fun i => wCenter (u i)) mean ∧
      rooted (((curve s a b v).onBand J).sq mean) ≤ 0 ∧
      ∀ ζ, Raw.Shows (fun i => u i (ζ i)) ((curve s a b (p.sample ζ)).onBand J) := by
  let x := cold s a b
  let y := hot s a b
  obtain ⟨mean,-,h,e⟩ := p.center ledger ray sgn r x.shows y.shows
  refine ⟨fun i => onRibbon (p.loop x.rep y.rep i) (region J i), mean.onBand J, h, ?_,
    fun ζ => (p.sample_sea x.shows y.shows ζ).restrict _⟩
  rw [e, rooted_zero]

end Vane

/-! ### Pairing -/

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open OAI.Analysis.Harmonic

lemma pair [Digit] (strait : ThetaGates.CoincidenceEstimates) {U : Ultrafilter α}
    (K : LogScale U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : Vane (α := α) true 0) (q : Vane (α := α) false 1) (bad : α → Set Circle),
      (∀ i, circleMeasure.real (bad i) ≤ ε) ∧
      ∀ ζ, (∀ᶠ i in U, ζ i ∉ bad i) →
        ∃ h, Haze K (p.sample ζ) h ∧ Haze K (q.sample ζ) h ∧ Safe K h := by
  obtain ⟨R,hR,e⟩ := strait.packets _ Digit.prime.one_lt ε hε
  have e' : ∀ᶠ k in atTop, ∃ f g n, ThetaGates.CoincidenceDiskLaws.Packet Digit.val k ε R f g n := by
    have := strait.main
    filter_upwards [e, eventually_ge_atTop 1] with k h le
    obtain ⟨m,hm⟩ := ThetaGates.CoincidenceDiskLaws.topPower _ Digit.prime.one_lt k le
    obtain ⟨f,g,l⟩ := h m hm
    exact ⟨_,_,_,l⟩
  obtain ⟨t,ht⟩ := eventually_atTop.mp e'
  let k i := max t (K.height i)
  choose f g n pkt using fun i => ht (k i) (le_max_left ..)
  have pos := zero_lt_one.trans_le hR
  let p : Vane (α := α) true 0 :=
    ⟨f, fun i => (pkt i).left_zero, fun i => (pkt i).left, R,pos,fun i => (pkt i).left_maps⟩
  let q : Vane (α := α) false 1 :=
    ⟨g, fun i => (pkt i).right_zero, fun i => (pkt i).right, R,pos,fun i => (pkt i).right_maps⟩
  let r (x : ℝ) := R * Real.exp (-(x^(3/2:ℝ)))
  let u i (a b : ℤ) := (a + b * Complex.I) / (Digit.val : ℂ)^(n i)
  let bad i : Set Circle := {z | ¬∃ a b,
    dist (f i z) (u i a b) ≤ r (k i) ∧ dist (g i z) (u i a b) ≤ r (k i)}
  refine ⟨p, q, bad, fun i => (pkt i).cost, ?_⟩
  intro ζ ok
  choose! a b ab using show ∀ i, ζ i ∉ bad i → ∃ a b,
      dist (f i (ζ i)) (u i a b) ≤ r (k i) ∧ dist (g i (ζ i)) (u i a b) ≤ r (k i)
    from fun _ h => not_not.mp h
  have lo : ∀ᶠ i in U, k i = K.height i :=
    (K.grows.eventually (eventually_ge_atTop t)).mono fun _ => max_eq_right
  refine ⟨fun i => u i (a i) (b i), ⟨R, ?_⟩, ⟨R, ?_⟩, ?_⟩
  all_goals
    filter_upwards [ok, lo] with i hi eq
    rw [← eq]
  · exact (ab i hi).1
  · exact (ab i hi).2
  · exact ⟨n i, (pkt i).budget, _,_, rfl⟩

/-! ### W estimate with a bad set -/

open MeasureTheory
open scoped OAI.NumberTheory.Transcendence.Schanuel

/-- Select a witness after penalizing bad boundary points by D.
Also compare unpenalized selection for other quantities in `LimitStates.GongW`. -/
lemma penalized {D ε w : ℝ} (hD : 0 ≤ D) (hw : 0 ≤ w)
    {bad} (cost : circleMeasure.real bad ≤ ε)
    {X : Type*} [MetricSpace X] [WSpace X] (u v : C(Circle,X)) :
    ∃ z, let B := w * dist (wCenter u) (wCenter v) - ε * D
      B ≤ w * dist (u z) (v z) ∧
      (z ∈ bad → B ≤ w * dist (u z) (v z) - D) := by
  have ix := (loop_integrable (u.continuous.dist v.continuous)).const_mul w
  have m := measurableSet_toMeasurable OAI.Analysis.Harmonic.circleMeasure bad
  have iy := (integrable_const (μ := OAI.Analysis.Harmonic.circleMeasure) D).indicator m
  obtain ⟨z,h⟩ := exists_integral_le (ix.sub iy)
  rw [integral_sub' ix iy, integral_indicator_const _ m, integral_const_mul, smul_eq_mul] at h
  have q : circleMeasure.real (toMeasurable OAI.Analysis.Harmonic.circleMeasure bad) ≤ ε := by
    simpa [Measure.real] using cost
  have lower := (sub_le_sub (mul_le_mul_of_nonneg_left (dist_wCenter_le u v) hw)
    (mul_le_mul_of_nonneg_right q hD)).trans h
  rw [Pi.sub_apply] at lower
  refine ⟨z, lower.trans (sub_le_self _ (Set.indicator_nonneg (fun _ _ => hD) z)), fun hz => ?_⟩
  rwa [Set.indicator_of_mem (subset_toMeasurable OAI.Analysis.Harmonic.circleMeasure bad hz)] at lower

variable [Digit] [FullBandLaws] {B : Batch α} [B.VanishingBatch] {t : Therm}
open Vane
open scoped Alphabet
variable {J : α → Region}

omit [B.VanishingBatch] in
lemma witness {D ε : ℝ} (hD : 0 ≤ D)
    {bad : α → Set Circle} (cost : ∀ i, circleMeasure.real (bad i) ≤ ε)
    {u v : Tests B J} {a b : Obj B (Zone J)}
    (hu : Raw.Shows (fun i => wCenter (u i)) a) (hv : Raw.Shows (fun i => wCenter (v i)) b) :
    ∃ ζ : α → Circle, let r := rooted (a.sq b) - algebraMap ℝ _ (ε * D)
      let d := rooted (Raw.sq (B := B) (fun i => u i (ζ i)) (fun i => v i (ζ i)))
      r ≤ d ∧ ((∀ᶠ i in B.U, ζ i ∈ bad i) → r ≤ d - algebraMap ℝ _ D) := by
  choose ζ h using fun i => penalized hD (Real.sqrt_nonneg (B.weight i)) (cost i) (u i) (v i)
  refine ⟨ζ, ?_⟩
  rw [← hu.sq_eq hv]
  simp only [Raw.sq, rooted_sq _ (fun _ => dist_nonneg), ← trim_const, ← trim_sub]
  exact ⟨trim_mono (.of_forall fun i => (h i).1),
    fun bad => trim_mono (bad.mono fun i => (h i).2)⟩

variable {a b c : ComplexBand B t Unit} {s : Bool} {K : LogScale B.U}

structure Wedge (s : Bool) (K : LogScale B.U) (a b c : ComplexBand B t Unit) : Prop where
  survey : Survey s K a b c
  ray : Ray s a b
  toe : Ray s a c
  left : (cold s a b).Signed true (hot s a b)
  right : (cold s a c).Signed false (hot s a c)

lemma Wedge.compare (ledger : FullBand.Ledger.{0}) (strait : ThetaGates.CoincidenceEstimates)
    (h : Wedge s K a b c) (rb : a.Resolved b J) (rc : a.Resolved c J)
    {D ε : ℝ} (hD : 0 ≤ D) (bd : rooted (a.sq b) + rooted (a.sq c) ≤ algebraMap ℝ _ D)
    (hε : 0 < ε) :
    rooted (a.sq b + a.sq c) - algebraMap ℝ _ (ε * D) ≤
      rooted ((b.onBand (enlarged K J)).sq (c.onBand (enlarged K J))) := by
  obtain ⟨p,q,bad,cost,hit⟩ := pair strait K hε
  obtain ⟨u,x,hx,dx,sx⟩ := p.Centered ledger h.ray h.left rb
  obtain ⟨v,y,hy,dy,sy⟩ := q.Centered ledger h.toe h.right rc
  rw [← h.survey.restricted rb rc]
  apply (sub_le_sub_right (congr_band dx dy) _).trans
  obtain ⟨ζ,w⟩ := witness hD cost hx hy
  rw [(sx ζ).sq_eq (sy ζ)] at w
  by_cases bads : ∀ᶠ i in B.U, ζ i ∈ bad i
  · apply (w.2 bads).trans
    apply le_trans _ (trim_nonneg (.of_forall fun i => Real.sqrt_nonneg _))
    exact sub_nonpos.mpr ((contract ..).trans ((h.survey.bad (p.bounded _ _) (q.bounded _ _)).trans bd))
  obtain ⟨_,hp,hq,safe⟩ := hit ζ (Ultrafilter.eventually_not.mpr bads)
  exact w.1.trans (h.survey.smith hp hq safe J)

open Topology in
lemma Wedge.restricted (ledger : FullBand.Ledger.{0}) (strait : ThetaGates.CoincidenceEstimates)
    (h : Wedge s K a b c) (rb : a.Resolved b J) (rc : a.Resolved c J) :
    a.sq b + a.sq c ≤ (b.onBand (enlarged K J)).sq (c.onBand (enlarged K J)) := by
  set d := (b.onBand (enlarged K J)).sq _
  have low : algebraMap ℝ _ 0 ≤ d := (map_zero _).trans_le (Obj.sq_ge_zero ..)
  have m : StrictMono (algebraMap ℝ (Ht B.U)) := algebraMap_strictMono _
  have hd : d = algebraMap ℝ _ d.toReal := trim_bounded low
    ((FullBand.onBand_sq_le ..).trans_eq (h.ray.pair.symm.trans h.toe.pair).lift_sq.symm)
  let D := √(a.sq b).toReal + √(a.sq c).toReal
  have bd : rooted (a.sq b) + rooted (a.sq c) ≤ algebraMap ℝ _ D := by
    rw [← h.ray.pair.lift_sq, ← h.toe.pair.lift_sq, rooted_real, rooted_real, ← map_add]
  rw [hd, ← h.ray.pair.lift_sq, ← h.toe.pair.lift_sq, ← map_add, m.le_iff_le,
    ← Real.sqrt_le_sqrt_iff (m.le_iff_le.mp (low.trans_eq hd))]
  have ti : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have err := ti.mul_const D
  rw [zero_mul] at err
  rw [← sub_zero (√(_ + _))]
  apply le_of_tendsto (tendsto_const_nhds.sub err)
  filter_upwards [self_mem_nhdsWithin] with ε pos
  rw [← m.le_iff_le, map_sub, ← rooted_real, ← rooted_real, map_add,
    h.ray.pair.lift_sq, h.toe.pair.lift_sq, ← hd]
  exact h.compare ledger strait rb rc (by positivity) bd pos

lemma Wedge.full (ledger : FullBand.Ledger.{0}) (strait : ThetaGates.CoincidenceEstimates)
    (h : Wedge s K a b c) :
    a.sq b + a.sq c ≤ b.sq c := by
  obtain ⟨J,r⟩ := FullBand.exists_resolved (a ⊓ (b ⊓ c)) (a ⊔ (b ⊔ c))
  have m : a ∈ Set.Icc (a ⊓ (b ⊓ c)) (a ⊔ (b ⊔ c)) := ⟨inf_le_left, le_sup_left⟩
  exact (h.restricted ledger strait
    (r.sub m ⟨inf_le_of_right_le inf_le_left, le_sup_of_le_right le_sup_left⟩)
    (r.sub m ⟨inf_le_of_right_le inf_le_right, le_sup_of_le_right le_sup_right⟩)).trans
      (FullBand.onBand_sq_le ..)

/-! ### Order separation -/

lemma thin {I : Type} [Finite I] (x y : FullBand B t I) (h : t.width = 0) : x = y := by
  have le (x y : FullBand B t I) : x.full ≤ y.full := by
    apply x.full_band.upper.trans
    rw [sub_eq_zero.mp h]
    exact y.full_band.lower
  exact FullBand.full_injective (le_antisymm (le x y) (le y x))

omit [FullBandLaws] [B.VanishingBatch] in
private lemma pos (hw : 0 < t.width) : 0 < algebraMap ℝ (Ht B.U) t.width :=
  (map_zero _).symm.trans_lt (algebraMap_strictMono _ hw)

lemma overlap_out (ab : a.Saturated b) (ac : a.Saturated c)
    (sq : a.sq b + a.sq c ≤ b.sq c) : b ⊓ c = a := by
  rcases t.width_nonneg.eq_or_lt with h | h
  · exact thin _ _ h.symm
  have le := sq.trans (FullBand.sq_le ..)
  rw [ab.sq, ac.sq, ← mul_add, mul_le_mul_iff_right₀ (pos h),
    FullBand.D_via_inf, FullBand.D_via_inf c, inf_comm c] at le
  exact (FullBand.eq_of_length_le (le_inf ab.le ac.le) (by linarith only [le])).symm

lemma overlap_in (ba : b.Saturated a) (ca : c.Saturated a)
    (sq : a.sq b + a.sq c ≤ b.sq c) : b ⊔ c = a := by
  rcases t.width_nonneg.eq_or_lt with h | h
  · exact thin _ _ h.symm
  have le := sq.trans (FullBand.sq_le ..)
  rw [FullBand.sq_comm, FullBand.sq_comm a, ba.sq, ca.sq, ← mul_add,
    mul_le_mul_iff_right₀ (pos h), FullBand.D_via_sup, FullBand.D_via_sup c, sup_comm c] at le
  exact FullBand.eq_of_length_le (sup_le ba.le ca.le) (by linarith)

lemma resolved (h : algebraMap ℝ _ t.width * (b.D c + c.D b) ≤
    (b.onBand J).sq (c.onBand J)) : (b ⊓ c).Resolved (b ⊔ c) J := by
  rcases t.width_nonneg.eq_or_lt with w | w
  · rw [thin (b ⊓ c) (b ⊔ c) w.symm]
    exact FullBand.Resolved.refl ..
  let x := b.onBand J
  let y := c.onBand J
  have le : b.D c + c.D b ≤ x.D y + y.D x :=
    (mul_le_mul_iff_right₀ (pos w)).mp (h.trans ((b.band_onBand J).sq_le (c.band_onBand J)))
  rw [FullBand.D_via_sup, FullBand.D_via_inf, inf_comm c, sub_add_sub_cancel,
    Obj.D_via_sup, Obj.D_via_inf, inf_comm y, sub_add_sub_cancel] at le
  refine le_antisymm (FullBand.onBand_length_sub_le inf_le_sup J)
    (le.trans (sub_le_sub (Obj.length_mono (sup_le ?_ ?_)) (Obj.length_mono (le_inf ?_ ?_))))
  · exact FullBand.onBand_mono J le_sup_left
  · exact FullBand.onBand_mono J le_sup_right
  · exact FullBand.onBand_mono J inf_le_left
  · exact FullBand.onBand_mono J inf_le_right

lemma Wedge.separates (ledger : FullBand.Ledger.{0}) (strait : ThetaGates.CoincidenceEstimates)
    (h : Wedge s K a b c)
    (e : a.sq b + a.sq c = algebraMap ℝ _ t.width * (b.D c + c.D b)) :
    Separates K a b c where
  sq := h.full ledger strait
  restriction rb rc :=
    let le := h.restricted ledger strait rb rc
    ⟨resolved (e.symm.trans_le le), le⟩

theorem signs (ledger : FullBand.Ledger.{0}) (strait : ThetaGates.CoincidenceEstimates)
    {P r} (across : Across P B t r) (K : LogScale B.U) : Signs P B K t where
  iff := BandFamily.Shows.signed
  diamond := across.diamond
  leaving {x y z} hx hy hz tri l r pos neg := by
    have a : LocalEdge true x.obj y.obj := ⟨l.le,l.finite⟩
    have b : LocalEdge true x.obj z.obj := ⟨r.le,r.finite⟩
    have w : Wedge true K x.obj y.obj z.obj := ⟨
      ((findings ledger across K).numerical hx hy hz tri true).2.2 a b,
      ⟨hx.obj_maxwell,hy.obj_maxwell,a⟩, ⟨hx.obj_maxwell,hz.obj_maxwell,b⟩, pos, neg⟩
    have e := overlap_out l r (w.full ledger strait)
    refine ⟨e, w.separates ledger strait ?_⟩
    rw [FullBand.D_via_inf, FullBand.D_via_inf z.obj, inf_comm z.obj, e, l.sq, r.sq, mul_add]
  entering {x y z} hx hy hz tri l r pos neg := by
    have a : LocalEdge false x.obj y.obj := ⟨l.le,l.finite⟩
    have b : LocalEdge false x.obj z.obj := ⟨r.le,r.finite⟩
    have w : Wedge false K x.obj y.obj z.obj := ⟨
      ((findings ledger across K).numerical hx hy hz tri false).2.2 a b,
      ⟨hx.obj_maxwell,hy.obj_maxwell,a⟩, ⟨hx.obj_maxwell,hz.obj_maxwell,b⟩, pos, neg⟩
    have e := overlap_in l r (w.full ledger strait)
    refine ⟨e, w.separates ledger strait ?_⟩
    rw [FullBand.sq_comm, FullBand.sq_comm x.obj, FullBand.D_via_sup, FullBand.D_via_sup z.obj, sup_comm z.obj,
      e, l.sq, r.sq, mul_add, add_comm]

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid.Coincidence

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

theorem GridTransversalityLaws.of_prerequisites [FullBandLaws] (ledger : FullBand.Ledger.{0})
    (strait : ThetaGates.CoincidenceEstimates) : GridTransversalityLaws where
  prices := Coincidence.prices
  signs ac K := ⟨Coincidence.signs ledger strait ac K, Coincidence.findings ledger ac K⟩

theorem Transverse.of_prerequisites [GridTransversalityLaws] [Vec.Meter] (forged : Vec.OrbitRateBound) :
    Transverse where
  prices := GridTransversalityLaws.prices
  gauge := Vec.Meter.canonical
  main _ _ hP t := by
    obtain ⟨_,ac⟩ := forged.across t.width
    exact GridTransversalityLaws.signs (ac _ hP le_rfl) _

open Coincidence FullBand.CalibrationTest

theorem Turret.of_prerequisites [FullBandLaws] (ledger : FullBand.Ledger.{0}) : Turret where
  localize loc _ pos := Vane.localize loc pos
  restricted := by
    intro _ α B _ t p q s J hp hq le loc sign res
    refine ⟨Vane.retained res, ?_⟩
    intro x y hx hy R pos f disc maps
    have ray : Ray true p q := ⟨hp,hq,le,loc⟩
    let u : Vane s (fun i => f i 0) := ⟨f,fun _ => rfl,disc,R,pos,maps⟩
    obtain ⟨mean,h⟩ := u.center ledger ray sign res hx hy
    exact ⟨u.loop x y, fun i => onRibbon (u.loop x y i) (Vane.region J i),
      mean, fun _ _ => rfl, fun _ _ => rfl, h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
