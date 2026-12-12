module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.LaurentCost

import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.TensorPowerBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.TwoPlaceSampling
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent.LocalInterpolation
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FinitePlace
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# A common Laurent-matrix cost at two places

The archimedean and p-adic comparison estimates use the same vector of
scaled logarithmic radii. Tensor powers and coefficient extraction give
the local estimates. Passing to a limit as the p-adic charge tends to
zero proves exact additivity of the common cost.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open PeriodRelations Schanuel Presentation ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Places PlaceComparison
open Tensor Tensor.Flat Filter Topology
open scoped Classical

namespace Power

variable {v : Profile} {t h c : ℝ}

section
variable {X Y : Type} [Fintype X] [Fintype Y]
  [DecidableEq Y] {M : Matrix X Y ℂ}

lemma eu_pays [Nonempty X] (hn : vec M ≠ 0) {σ : Arch} (hc : MatrixHeight.LocalBound (.arch σ) c M) :
    Real.log (eu (σ ∘ vec M)) ≤ size X / 2 + c := by
  apply VolumeComparison.log_frobeniusNorm_le M hn σ
  convert hc.arch using 1
  congr!

lemma lmax_pays (hn : vec M ≠ 0) {w : Place} (hc : MatrixHeight.LocalBound w c M) :
    w.lmax (vec M) ≤ c :=
  w.lmax_le hn (fun i => hc.entry i.1 i.2)

end

/-! ## Archimedean drive -/

abbrev meter (s : Sample v t) : Meter v t where
  w := .arch 1
  src := .arch s.σ
  σ := s.σ.toAlgHom.toRingHom
  pos := s.P.tpos
  tax := t/2
  log := s.P.log
  cap L M hn _ hc := by
    have := s.P.tpos
    refine (s.upper L _).trans ?_
    linear_combination t * eu_pays hn hc
  smul L := s.P.log_smul L
  pow := s.P.log_pow
  pull hl hf _ hx := Real.log_le_log (s.P.pos _ hx) (s.P.pull_le hl hf _)
  pull_eq hl hf x hx := congrArg _ (s.P.pull_eq hl hf x hx)
  sum := s.P.log_sum_le

variable {X J : Type} [Fintype J] [Fintype X] {r : J → ℝ} {A : Row J X}

section
variable [Nonempty X] {μ : Law}

lemma value (s : Sample v t) (z : J → ℂˣ) :
    (meter s).value A h z = warm A h s z := by
  rw [warm, Gen.fee, Gen.face_eq]
  rfl

lemma finite {n : ℕ} (hc : Laurent.Paid μ c A.mat) {s : RowSector A n} {a}
    (ha : paper A s a ≠ 0) :
    μ.fin (fun w => (Place.fin w).lmax (paper A s a)) ≤ n*c := by
  obtain ⟨B,hB,h0,hc,hpay⟩ := hc
  have hp := μ.fin_mono (LogBoundedOn.lmax (paper A s a)) (hB.fin.const_mul n)
    (fun w => lmax_pays ha (pays A s a (hpay (.fin w))))
  rw [mean_const_mul] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (μ.arch_nonneg hB.arch (fun _ => h0 _))).trans hc)
    (Nat.cast_nonneg _))

lemma receipt (hv : Score.Conic v)
    (b : JointMean μ v t) (hc : Laurent.Paid μ c A.mat)
    {f} (hf : SampleLogBounded f)
    (hf' : ∀ σ z, Radius r t z → warm A h σ z ≤ f σ) :
    Receipt A v r h t c (b.arch f) := by
  intro n hn s a ha k d m mv
  have bridge := b.bridge mv _ ha
  rw [VolumeComparison.ice_translate hv] at bridge
  let z : ComplexPhase (fun j => r j / t) := Classical.arbitrary _
  obtain ⟨G⟩ := Laurent.exists_interpolationGrid (.arch 1) J (n * deg A)
  have hj (σ : Sample v t) (i) :
      (meter σ).value A h (z.val * G.u i) ≤ f σ := by
    rw [value]
    apply hf'
    intro j
    rw [Pi.mul_apply, Units.val_mul, norm_mul, z.radius,
      show ‖(G.u i j : ℂ)‖ = 1 from G.unit i j, mul_one]
  have arch := b.mono (SampleLogBounded.price (dock A s h) (paper A s a))
    ((hf.const_mul n).add (SampleLogBounded.const
      (loss A h t n + n*(h + t/2)*size X - credit r a)))
    (fun σ => (meter σ).audit hn G (r := r) z.radius (hj σ) ha)
  rw [mean_add, mean_const_mul, b.const] at arch
  have := b.tpos
  unfold weight
  linear_combination bridge + arch + t * finite hc ha

end

/-! ## Finite-place drive -/

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup]
variable {u : LocalPriceExtension p} {μ : ProductFormula.Law p}

abbrev meterₚ (s : PadicSample u v t) : Meter v t where
  w := .fin LocalWeights.valuationPlace
  src := ProductFormula.padicPlace s.σ
  σ := s.π
  pos := s.P.tpos
  tax := 0
  log := s.P.log
  cap L M hn _ hc := by
    have := s.P.tpos
    refine (s.upper L _).trans ?_
    linear_combination t * lmax_pays hn hc
  smul L := s.P.log_smul L
  pow := s.P.log_pow
  pull hl _ _ hx := Real.log_le_log (s.P.pos _ hx) (s.P.pull_le hl _)
  pull_eq hl hf x hx := congrArg _ (s.P.pull_eq hl hf x hx)
  sum {Y I} _ _ _ _ _ _ hs hl _ hx _ hb := by
    have := s.P.tpos
    linear_combination s.P.log_sum_le hs hl hx hb +
      t * Real.log_nonneg (show 1 ≤ (Fintype.card I : ℝ) by exact_mod_cast Fintype.card_pos)

variable [Nonempty X]

lemma valueₚ (s : PadicSample u v t) (z : J → ℂˣ) :
    (meterₚ s).value A h z = warmₚ A h s z := by
  rw [Meter.value, show (meterₚ s).tax = 0 from rfl, add_zero, warmₚ, dite_eq_left ‹Nonempty X›]
  rfl

omit [HasFullValueGroup] in
lemma other {n : ℕ} (hc : Laurent.Paid μ.toLaw c A.mat) {s : RowSector A n} {a}
    (ha : paper A s a ≠ 0) :
    μ.arch (fun σ => Real.log (eu (σ ∘ paper A s a))) +
      μ.unpaid (fun w => (ProductFormula.awayPlace w).lmax (paper A s a)) ≤
      n * (c + size X / 2) := by
  obtain ⟨B,hB,h0,hc,hpay⟩ := hc
  have hp := μ.unpaid_mono (LogBoundedOn.lmax (paper A s a))
    ((hB.comp ProductFormula.awayPlace).const_mul n)
    (fun w => lmax_pays ha (pays A s a (hpay (ProductFormula.awayPlace w))))
  have hq := μ.arch_mono (ArchLogBounded.eu (paper A s a))
    ((ArchLogBounded.const (size (Fin n → X) / 2)).add (hB.arch.const_mul n))
    (fun σ => eu_pays ha (pays A s a (hpay (.arch σ))))
  rw [mean_const_mul] at hp
  rw [mean_add, μ.arch_const, mean_const_mul,
      show size (Fin n → X) = n * size X from by simp [size, Real.log_pow]] at hq
  have hr := μ.paid_nonneg (hB.comp ProductFormula.padicPlace) (fun _ => h0 _)
  change μ.arch (fun σ => B (.arch σ)) +
    (μ.paid (fun σ => B (ProductFormula.padicPlace σ)) + μ.unpaid (fun w => B (ProductFormula.awayPlace w))) ≤ c at hc
  linear_combination hq + hp + (n : ℝ) * (hc + hr)

def phases (J : Type) [Fintype J] : Ultrafilter (J → ℂˣ) :=
  (Laurent.exists_interpolationUltrafilter LocalWeights.valuationPlace J).choose

variable {z : J → ℂˣ}

lemma spin (hz : Radiusₚ r t z) : ∀ᶠ θ in phases J, Radiusₚ r t (z * θ) := by
  refine (Laurent.exists_interpolationUltrafilter LocalWeights.valuationPlace J).choose_spec.2.1.mono (fun θ h j => ?_)
  rw [Pi.mul_apply, Units.val_mul, map_mul, hz, show ν _ = 1 from h j, mul_one]

lemma realize (hz : Realize u r t z) : ∀ᶠ θ in phases J, Realize u r t (z * θ) := by
  refine (Laurent.exists_interpolationUltrafilter LocalWeights.valuationPlace J).choose_spec.1.mono (fun θ h j hj => ?_)
  obtain ⟨x,hx⟩ := hz j hj
  obtain ⟨n,hn,hθ⟩ := isOfFinOrder_iff_pow_eq_one.mp (h j)
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] n
  have : θ j ∈ rootsOfUnity n ℂ := hθ
  rw [← hζ.map_rootsOfUnity u.ι.injective] at this
  obtain ⟨y,-,hy⟩ := this
  exact ⟨x * (y : ℂ_[p]), by rw [map_mul, hx, Pi.mul_apply, ← hy]; rfl⟩

lemma receiptₚ (hv : Score.Conic v)
    (b : PadicJointMean μ u v t) (hc : Laurent.Paid μ.toLaw c A.mat) (hz : Radiusₚ r t z)
    {f} (hf : PadicSampleLogBounded f)
    (hf' : ∀ σ, ∀ᶠ θ in phases J, warmₚ A h σ (z * θ) ≤ f σ) :
    Receipt A v r h t c (b.paid f) := by
  intro n hn s a ha k d m mv
  have bridge := b.bridge mv _ ha
  rw [VolumeComparison.ice_translate hv] at bridge
  have test (σ : PadicSample u v t) :
      σ.P.log (dock A s h) (σ.π ∘ paper A s a) ≤
        n*f σ + (loss A h t n + n*(h + 0)*size X - credit r a) := by
    obtain ⟨G,hG⟩ := (Laurent.exists_interpolationUltrafilter LocalWeights.valuationPlace J).choose_spec.2.2 (n * deg A)
      (s := {θ | warmₚ A h σ (z * θ) ≤ f σ}) (hf' σ)
    exact (meterₚ σ).audit hn G hz (fun j => (valueₚ σ _).le.trans (hG j)) ha
  have paid := b.mono (PadicSampleLogBounded.price _ _) ((hf.const_mul n).add (PadicSampleLogBounded.const _)) test
  rw [mean_add, mean_const_mul, b.const] at paid
  have := b.tpos
  unfold weight
  linear_combination bridge + paid + t * other hc ha

/-! ## Price properness -/

def bell (s : PadicSample u v t) : ValuedVolumeData := ⟨t,s.P,.east⟩

variable (hv : Score.Conic v) (src : PlaceComparison.HasLocalCouplings u v μ)

include hv src in
lemma proper (A : Row J X) (r : J → ℝ) :
    (∀ h, ProperAt A v r h) ∧ BddBelow (Set.range (price A v r)) := by
  obtain ⟨c,hc⟩ := Laurent.exists_paid μ.toLaw A.mat
  obtain ⟨B,hB,-,-,hp⟩ := id hc
  let t := (1 : ℝ)
  let z : PadicPhase u (fun j => r j / t) := Classical.arbitrary _
  obtain ⟨b⟩ := src.2 t one_pos
  have hz : Radiusₚ r t z.val := z.radius
  have caps (h : ℝ) : ∃ k, Cap A v r h k := by
    obtain ⟨d,hd⟩ := Meter.crude A v r h t
    have hf : PadicSampleLogBounded (fun s : PadicSample u v t => d + t * B (ProductFormula.padicPlace s.σ)) :=
      (PadicSampleLogBounded.const _).add ((hB.comp _).const_mul t)
    exact ⟨_, Receipt.cap (receiptₚ hv b hc hz hf (fun s =>
      (spin hz).mono (fun θ hθ =>
        (valueₚ s _).ge.trans (hd (meterₚ s) _ hθ _ (hp _)))))⟩
  obtain ⟨s⟩ := b.nonempty
  let g := A.eval s.π z.val
  let K := g.volₚ (bell s) - t * B (ProductFormula.padicPlace s.σ)
  have low (h k) (hk : Cap A v r h k) : K ≤ k :=
    sub_le_iff_le_add.mpr ((g.vol_leₚ (bell s) h).trans
      ((valueₚ s z.val).ge.trans ((meterₚ s).upper_cap (hp _) hz hk)))
  have P (h) := properAt A (caps h) ⟨K, low h⟩
  exact ⟨P, K, Set.forall_mem_range.mpr (fun h => (P h).2 (fun k => low h k))⟩

include hv src in
lemma upper_p (s : PadicSample u v t) (hz : Radiusₚ r t z)
    (hc : Laurent.Pays (ProductFormula.padicPlace s.σ) c A.mat) :
    warmₚ A h s z ≤ price A v r h + t*c := by
  rw [← valueₚ]
  exact (meterₚ s).upper ((proper hv src A r).1 _) hc hz

/-! ## P-adic filter, replacing direct proof of an exact fusion rule

Take t successively smaller with generic phases. A property is eventually
true if the bath risk of missing it (as a generic-phase family) is O(t).
-/

structure Leaf (u : LocalPriceExtension p) (v : Profile) (J : Type) where
  t : ℝ
  s : PadicSample u v t
  z : J → ℂˣ

def watches (z : J → ℂˣ) (R : Set (Leaf u v J)) (s : PadicSample u v t) : Prop :=
  ∀ᶠ θ in phases J, (⟨t,s,z * θ⟩ : Leaf u v J) ∈ R

def cool (μ : ProductFormula.Law p) (u : LocalPriceExtension p) (v : Profile) (r : J → ℝ) : Filter (Leaf u v J) where
  sets := {R | ∃ k : ℝ, ∀ (t) (b : PadicJointMean μ u v t) (z), Radiusₚ r t z →
    (padicExpectationSpace b).failureProbability (watches z R) ≤ t*k}
  univ_sets := ⟨0, fun _ b z _ => by unfold watches; simp [ExpectationSpace.failureProbability_true]⟩
  sets_of_superset := by
    rintro R S ⟨k,hk⟩ h
    refine ⟨k, fun t b z hz => le_trans ?_ (hk t b z hz)⟩
    exact ExpectationSpace.failureProbability_antitone _ (fun _ hR => hR.mono (fun _ hx => h hx))
  inter_sets := by
    rintro R S ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l, fun t b z hz => ?_⟩
    rw [mul_add]
    refine le_trans ?_ ((ExpectationSpace.failureProbability_and_le_add ..).trans (add_le_add (hk t b z hz) (hl t b z hz)))
    exact ExpectationSpace.failureProbability_antitone _ (fun _ h => h.1.and h.2)

include src in
lemma neBot (r : J → ℝ) : (cool μ u v r).NeBot := by
  rw [Filter.neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨k,hk⟩
  have h : ∀ t : ℝ, 0 < t → 1 ≤ t*k := by
    intro t ht
    obtain ⟨b⟩ := src.2 t ht
    let z : PadicPhase u (fun j => r j / t) := Classical.arbitrary _
    have hf : (phases J).toFilter ≠ ⊥ := NeBot.ne inferInstance
    simpa [hf, ExpectationSpace.failureProbability, failureIndicator, watches, (padicExpectationSpace b).const_mean] using hk t b z.val z.radius
  have h0 : 1 ≤ 0*k := ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi 0) (tendsto_id.mul_const k)) (eventually_mem_nhdsWithin.mono h)
  norm_num at h0

omit [HasFullValueGroup] in
/-- Auxiliary scalar loss calculation: for a random variable bounded by
x+a, pay a again and save ε at generic misses for |y-x|<ε. -/
lemma rebate {x a ε : ℝ} (ha : 0 ≤ a)
    {T : Type} {F : Ultrafilter T} {y : T → ℝ} (hy : ∀ᶠ θ in F, y θ ≤ x + a) :
    ∀ᶠ θ in F, y θ ≤ x + 2*a - ε * failureIndicator (∀ᶠ θ in F, dist (y θ) x < ε) := by
  unfold failureIndicator
  split
  · filter_upwards [hy] with θ h
    linarith
  · rename_i bad
    filter_upwards [hy, Ultrafilter.eventually_not.mpr bad] with θ h h'
    rw [Real.dist_eq, not_lt, le_abs] at h'
    rcases h' with h' | h' <;> linarith

include hv src

lemma limit (A : Row J X) (r : J → ℝ) (h : ℝ) :
    Tendsto (fun w => warmₚ A h w.s w.z) (cool μ u v r) (𝓝 (price A v r h)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨c,hc⟩ := Laurent.exists_paid μ.toLaw A.mat
  obtain ⟨B,hB,h0,-,hp⟩ := id hc
  refine ⟨(2 * μ.paid (fun σ => B (ProductFormula.padicPlace σ)) + c + size X / 2) / ε, ?_⟩
  intro t b z hz
  rw [← mul_div_assoc, le_div_iff₀' hε]
  let x := price A v r h
  let hit (s : PadicSample u v t) := ∀ᶠ θ in phases J, dist (warmₚ A h s (z * θ)) x < ε
  have hf : PadicSampleLogBounded (fun s : PadicSample u v t =>
      x + 2 * (t * B (ProductFormula.padicPlace s.σ)) - ε * failureIndicator (hit s)) :=
    ((PadicSampleLogBounded.const _).add (((hB.comp _).const_mul _).const_mul _)).sub
      (((padicExpectationSpace b).logBounded_failureIndicator hit).const_mul _)
  have lower := Receipt.bound (receiptₚ hv b hc hz hf (fun s =>
      rebate (mul_nonneg b.tpos.le (h0 _))
        ((spin hz).mono (fun θ hθ => upper_p hv src s hθ (hp _)))))
    ((proper hv src A r).1 h)
  rw [mean_sub, mean_add, b.const, mean_const_mul, mean_const_mul,
      b.project (fun σ => B (ProductFormula.padicPlace σ)), mean_const_mul] at lower
  change ε * b.paid (fun s => failureIndicator (hit s)) ≤ _
  unfold x at lower
  linear_combination lower

lemma price_anti (A : Row J X) (r : J → ℝ) : Antitone (price A v r) := by
  have := neBot src r
  intro h k hk
  exact le_of_tendsto_of_tendsto' (limit hv src A r k) (limit hv src A r h)
    (fun w => (A.eval w.s.π w.z).fee_antiₚ (bell w.s) hk)

lemma price_prod {Y : Type} [Fintype Y] [Nonempty Y] (A : Row J X) (B : Row J Y)
    (r : J → ℝ) (h : ℝ) :
    price (A.prod B) v r h = price A v r h + price B v r h := by
  have := neBot src r
  refine tendsto_nhds_unique (limit hv src (A.prod B) r h)
    (((limit hv src A r h).add (limit hv src B r h)).congr (fun w => ?_))
  symm
  change ((A.prod B).eval w.s.π w.z).feeₚ (bell w.s) h = _
  rw [Row.eval_prod, Gen.fee_prodₚ]
  rfl

end Power

open Power

public theorem HasCommonLaurentCost.holds : HasCommonLaurentCost := by
  intro p _ _ μ u v _ hv src J _ r
  have emp {X : Type} [Fintype X] [IsEmpty X] (A : Row J X) :
      price A v r = fun _ => 0 :=
    funext fun _ => dite_eq_right (not_nonempty_iff.mpr ‹_›)
  exact ⟨{
    fee A := price A v r
    anti {X} _ A := by
      cases isEmpty_or_nonempty X
      · rw [emp]; exact antitone_const
      · exact price_anti hv src A r
    bdd {X} _ A := by
      cases isEmpty_or_nonempty X
      · rw [emp]; simp
      · exact (proper hv src A r).2
    empty A := congrFun (emp A)
    prod A B := price_prod hv src A B r
    upper A h _ s _ hz _ hc := by
      rw [← value]
      exact (meter s).upper ((proper hv src A r).1 h) hc hz
    upperₚ _ _ _ s _ hz _ hc := upper_p hv src s hz hc
    lower A _ _ b _ _ _ hg hx hr hc _ hf hf' :=
      Receipt.lower (receipt hv b hc hf hf') b.tpos ((proper hv src A r).1) hx hr hg
    lowerₚ A _ t b _ _ _ hg hx hr hc _ hf hf' := by
      let z : PadicPhase u (fun j => r j / t) := Classical.arbitrary _
      refine Receipt.lower (receiptₚ hv b hc z.radius hf ?_) b.tpos (proper hv src A r).1 hx hr hg
      intro s
      filter_upwards [spin z.radius, realize z.realize] with θ h₁ h₂ using hf' s _ h₁ h₂
  }⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
