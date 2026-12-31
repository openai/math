module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Calibration
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Hours
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Payment
import OAI.Probability.Langlands.LawLimit.LawMoment

/-!
# Optic–marker incidence is invariant under frequency shift

At a near-identity prime the calibrated readings before and after
one pitch are close. In the `Hours` law this holds also under incidence
with any optic, by monotonicity. Now chain two such pitches and use
the horizon hypothesis.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open Probability.Langlands

open ArithmeticIntersections
open scoped Ac ComplexConjugate

variable {s : Signal} {u : Set Trial}


def UnitSeconds (σ : Measure Trial) : Prop :=
  ∀ i, ∫ x, ‖x i‖ ^ 2 ∂σ = 1

variable {σ : Measure Trial}

theorem UnitSeconds.int (h : UnitSeconds σ) (i) : Integrable (fun x => ‖x i‖^2) σ :=
  by_contra fun hi => (one_ne_zero ((h i).symm.trans (integral_undef hi)))

private def energy (i : ℕ) (x : Trial × Trial) := ‖x.1 i - x.2 i‖^2

private theorem calc_energy {τ : Measure (Trial × Trial)} (h : UnitSeconds σ)
    (h₁ : τ.fst = σ) (h₂ : τ.snd = σ) (i : ℕ) :
    Integrable (energy i) τ ∧
      (∫ x, energy i x ∂τ) = 2 - 2 * (∫ x, conj (x.1 i) * x.2 i ∂τ).re := by
  let g x := ‖(x : Trial) i‖^2
  have a : Integrable g (τ.map Prod.fst) := (show Integrable g τ.fst from h₁.symm ▸ h.int i)
  have b : Integrable g (τ.map Prod.snd) := (show Integrable g τ.snd from h₂.symm ▸ h.int i)
  have a' : Integrable (fun x => g x.1) τ := a.comp_measurable measurable_fst
  have b' : Integrable (fun x => g x.2) τ := b.comp_measurable measurable_snd
  let k (x : Trial × Trial) := conj (x.1 i) * x.2 i
  have c : Integrable k τ := by
    have cm := (continuous_apply i).comp continuous_fst
      (Y := Trial) (X := Trial × Trial)
    refine (a'.add b').mono'
      ((Complex.continuous_conj.comp cm).mul ((continuous_apply i).comp continuous_snd)).aestronglyMeasurable ?_
    exact .of_forall fun x => by
      change ‖conj _ * _‖ ≤ ‖x.1 i‖^2 + ‖x.2 i‖^2
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖x.1 i‖ - ‖x.2 i‖)]
  have e : energy i = fun x => g x.1 + g x.2 - 2 * RCLike.re (k x) := by
    funext x
    simp [energy, g, k, Complex.sq_norm, Complex.normSq_apply]
    ring
  have aa : (∫ x, g x.1 ∂τ) = 1 :=
    (integral_map measurable_fst.aemeasurable a.aestronglyMeasurable).symm.trans
      (show (∫ x, g x ∂τ.fst) = 1 from h₁.symm ▸ h i)
  have bb : (∫ x, g x.2 ∂τ) = 1 :=
    (integral_map measurable_snd.aemeasurable b.aestronglyMeasurable).symm.trans
      (show (∫ x, g x ∂τ.snd) = 1 from h₂.symm ▸ h i)
  have ab : Integrable (fun x => g x.1 + g x.2) τ := a'.add b'
  rw [e]
  refine ⟨ab.sub (c.re.const_mul 2), ?_⟩
  rw [integral_sub ab (c.re.const_mul 2), integral_add a' b', integral_const_mul,
    integral_re c, aa, bb, one_add_one_eq_two]
  rfl

private theorem mismatch {ι : Type} {l : Ultrafilter ι} [IsFiniteMeasure σ] (h : UnitSeconds σ)
    (τ : ι → Measure (Trial × Trial)) (h₁ : ∀ n, (τ n).fst = σ)
    (h₂ : ∀ n, (τ n).snd = σ) (pr : ∀ n, IsProbabilityMeasure (τ n))
    (lim : ∀ i, Tendsto (fun n => ∫ x, conj (x.1 i) * x.2 i ∂(τ n)) l (𝓝 1))
    (hu : MeasurableSet u) :
    Tendsto (fun n => (τ n).real (u ×ˢ uᶜ)) l (𝓝 0) := by
  obtain ⟨μ, hl, e₁, e₂⟩ := LawLimit.of_fixed_marginals (u := l)
    (.of_forall fun n => ⟨pr n, h₁ n, h₂ n⟩)
  have eq (i : ℕ) : ∀ᵐ x ∂μ, x.1 i = x.2 i := by
    have ht : Tendsto (fun n => ∫ x, energy i x ∂(τ n)) l (𝓝 0) := by
      simp_rw [fun n => (calc_energy h (h₁ n) (h₂ n) i).2]
      simpa using ((Complex.continuous_re.continuousAt.tendsto.comp (lim i)).const_mul 2).const_sub 2
    have ne x : 0 ≤ energy i x := sq_nonneg _
    have hi := (calc_energy h e₁ e₂ i).1
    have he : (∫ x, energy i x ∂μ) = 0 := by
      refine le_antisymm ?_ (integral_nonneg ne)
      by_contra! pos
      obtain ⟨r,hr,hr'⟩ := exists_between pos
      have hm : Continuous (energy i) :=
        (((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply i).comp continuous_snd)).norm.pow _
      obtain ⟨_,a,b⟩ := ((hl.eventually_lt_integral hm ne hi
        (.of_forall fun n => (calc_energy h (h₁ n) (h₂ n) i).1) hr').and
        (ht.eventually_lt_const hr)).exists
      exact a.not_gt b
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall ne) hi).mp he] with x hx
    simpa [energy, sub_eq_zero] using hx
  have e : μ.real (u ×ˢ uᶜ) = 0 := by
    have : μ (u ×ˢ uᶜ) = 0 := by
      rw [← compl_mem_ae_iff]
      filter_upwards [ae_all_iff.mpr eq] with x hx h
      exact h.2 ((funext hx) ▸ h.1)
    simp [Measure.real,this]
  rw [← e]
  exact hl.real_rect (.of_forall fun n => ⟨(h₁ n).trans e₁.symm, (h₂ n).trans e₂.symm⟩) hu hu.compl


theorem Signal.Valid.eventually_close (sV : s.Valid) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∃ p ∈ s.primes a b t, dist (s.rho p 1) 1 < ε := by
  have := sV.prob
  let f (x : ℂ) := max 0 (ε - dist x 1)
  have cf : Continuous f :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have c x : |f x| ≤ ε :=
    (abs_of_nonneg (le_max_left ..)).trans_le (max_le hε.le (sub_le_self _ dist_nonneg))
  have ip : 0 < ∫ x, f x ∂s.μ := by
    refine (integral_pos_iff_support_of_nonneg (fun _ => le_max_left ..)
      (.of_bound cf.aestronglyMeasurable ε (.of_forall c))).mpr
      ((Measure.mem_support_iff_forall _).mp sV.support _ ?_)
    exact cf.continuousAt.eventually_ne (by simp [f]; linarith : f 1 ≠ 0)
  filter_upwards [(sV.horizon a b hab f cf ⟨_,c⟩).eventually_const_lt
    (mul_pos (sub_pos.mpr hab) ip)] with t ht
  by_contra! he
  refine ht.ne' (Finset.sum_eq_zero fun p hp => ?_)
  change weightP p * f _ = 0
  rw [show f (s.rho p 1) = 0 from max_eq_left (sub_nonpos.mpr (he p hp)), mul_zero]

private theorem hops (sV : s.Valid) {a δ : ℝ} (hδ : 0 < δ) :
    ∃ p q : ℕ → Nat.Primes, (∀ n, p n ∈ s.good ∧ q n ∈ s.good ∧
      a-δ ≤ logPrime (p n) - logPrime (q n) ∧ logPrime (p n) - logPrime (q n) ≤ a) ∧
      Tendsto (fun n => s.rho (p n) 1) atTop (𝓝 1) ∧ Tendsto (fun n => s.rho (q n) (-1)) atTop (𝓝 1) := by
  obtain ⟨f, fp, ft⟩ := exists_seq_strictAnti_tendsto (0 : ℝ) |>.imp fun _ h => h.2
  have both n := ((sV.eventually_close (show a - δ/2 < a by linarith) (fp n)).and
    (sV.eventually_close (half_pos hδ) (fp n))).exists
  simp only [Signal.mem_primes, mem_Ioo] at both
  choose t a₁ a₂ using both
  choose p p₁ p₂ using a₁
  choose q q₁ q₂ using a₂
  refine ⟨p,q, fun n => ⟨(p₁ n).1, (q₁ n).1, by linarith [(p₁ n).2,(q₁ n).2],
    by linarith [(p₁ n).2,(q₁ n).2]⟩, ?_, ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (p₂ n).le) ft)
  · refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) ft)
    rw [sV.symmetric _ (q₁ n).1, ← map_one (starRingEnd ℂ), Complex.dist_conj_conj]
    exact (q₂ n).le

namespace SlotTape

def count {R : Arith} {L : ℝ} {X} [MeasurableSpace X] (t : SlotTape R L X)
    (I : t.base.Cut) (u : Set X) (B : Box L) :=
  rk (I ⊓ (t.mark B).cell u)

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : SlotTape R L Trial}

namespace Calibrated

variable [Arith.Excess R] [Arith.IsDense R] [∀ p, (P.spec p).Good] {I : t.base.Cut}
    (c : t.Calibrated P s) (v : t.Valid P s.good σ) (sV : s.Valid) (unit : UnitSeconds σ)
    (hi : t.Optic I) (hu : MeasurableSet u)

include v hi hu in
private theorem one {p j B C r} (h : t.Reads s.good p j B C r) :
    t.count I u B ≤ t.count I u (pitch B p j) +
      (t.mult * B.mass) * (t.lensPair P p r B C).law.real (u ×ˢ uᶜ) := by
  obtain ⟨ν,w⟩ := v.hours h.mem h.src
  have := w.finite I
  have := w.finite ⊤
  unfold count
  rw [← w.single hi _ hu, ← pitch_zero B p]
  rw [← w.single hi 0 hu, pitch_zero]
  have sub : ((· 0) ⁻¹' u : Set (ℤ → Trial)) ⊆ _ :=
    show _ ⊆ (· j) ⁻¹' u ∪ two 0 j ⁻¹' (u ×ˢ uᶜ) from fun x hx =>
      (em (x j ∈ u)).imp id (fun hn => ⟨hx,hn⟩)
  refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add le_rfl ?_))
  have eq := real_map (σ := ν ⊤) (measurable_two 0 j) (hu.prod hu.compl)
  rw [w.pair_zero v h, measureReal_nnreal_smul_apply, Real.coe_toNNReal _
    (mul_pos v.mult_pos B.mass_pos).le] at eq
  rw [eq]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (w.mono hi v.optic_top le_top _)

include c v hi hu unit

private theorem series (j : ℤ) {p : ℕ → Nat.Primes} (hp : ∀ n, p n ∈ s.good)
    (lim : Tendsto (fun n => s.rho (p n) j) atTop (𝓝 1))
    (B : ℕ → Box L) (fit : ∀ n, (B n).mass < t.width)
    {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ e : ℕ → ℝ, Tendsto e l (𝓝 0) ∧ ∀ n, t.count I u (B n) ≤
      t.count I u (pitch (B n) (p n) j) + e n := by
  choose C r h using fun n => exists_reads (hp n) j (fit n)
  let τ n := (t.lensPair P (p n) (r n) (B n) (C n)).law
  have := v.prob
  have hm := mismatch (l := l) unit τ (fun n => v.lensPair_map_fst (h n))
    (fun n => v.lensPair_map_snd (h n)) (fun n => v.lensPair_prob (h n))
    (fun i => (lim.mono_left hl).congr (fun n => (c.moment (h n) i).symm)) hu
  have ht := hm.const_mul (t.mult * t.width)
  rw [mul_zero] at ht
  exact ⟨_, ht, fun n => (one v hi hu (h n)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fit n).le v.mult_pos.le) measureReal_nonneg))⟩

include sV

private theorem trimmed (A B : Box L) (fit : B.mass < t.width) {δ x : ℝ} (hδ : 0 < δ)
    (sub : ∀ a, x-δ ≤ a → a ≤ x → A.shift a ≤ B) :
    t.count I u A ≤ t.count I u B := by
  obtain ⟨p,q,hpq,hp,hq⟩ := hops sV (a := x) hδ
  have ha : A.mass < t.width := by
    rw [← mass_shift A x]
    exact (mass_mono (sub x (by linarith) le_rfl)).trans_lt fit
  have h := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨e,et,he⟩ := series c v unit hi hu 1 (fun n => (hpq n).1) hp
    (fun _ => A) (fun _ => ha) h
  obtain ⟨d,dt,hd⟩ := series c v unit hi hu (-1) (fun n => (hpq n).2.1) hq
    (fun n => pitch A (p n) 1) (fun _ => by rwa [pitch_mass]) h
  have lim := ((dt.const_add (t.count I u B)).add et)
  rw [add_zero, add_zero] at lim
  refine ge_of_tendsto lim (.of_forall fun n => ?_)
  refine (he n).trans (add_le_add ((hd n).trans (add_le_add ?_ le_rfl)) le_rfl)
  apply rk_mono
  apply inf_le_inf le_rfl
  refine v.mark_mono ?_ fit u
  exact le_trans (le_of_eq (by ext <;> simp [pitch, sub_eq_add_neg, add_assoc]))
    (sub _ (hpq n).2.2.1 (hpq n).2.2.2)

private theorem shift_le (B : Box L) (fit : B.mass < t.width) (x : ℝ) :
    t.count I u B ≤ t.count I u (B.shift x) := by
  let D := t.count I u (B.shift x)
  let k := t.mult * B.age * σ.real u
  have lim : Tendsto (fun d => D + k * d) (𝓝[>] (0 : ℝ)) (𝓝 D) := by
    simpa only [id_eq,mul_zero, add_zero] using
      ((tendsto_id.mono_left nhdsWithin_le_nhds
        : Tendsto (fun d => d) (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul k).const_add D
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT B.band.len_pos] with d hd
  have dsmall : d < B.band.hi - B.band.lo := hd.2
  let I' : FBand L :=
    ⟨B.band.lo+d, B.band.hi, by linarith,
      by linarith [hd.1,B.band.short]⟩
  let A := B.withBand I'
  have he : A ≤ B := ⟨⟨le_add_of_nonneg_right hd.1.le,le_rfl⟩,le_rfl⟩
  have comp : t.count I u A ≤ D :=
    trimmed c v sV unit hi hu A (B.shift x) (by rwa [mass_shift]) (x := x) hd.1
      (fun a ha ha' => ⟨⟨show B.band.lo + x ≤ B.band.lo + d + a by linarith,
        add_le_add le_rfl ha'⟩, le_rfl⟩)
  refine le_trans ?_ (add_le_add comp le_rfl)
  have vol : A.mass = B.mass - B.age * d := by
    simp only [Box.mass, A, Box.withBand_age, Box.withBand_band, FBand.len, I']
    ring
  have s := rk_mono (sup_le_sup (le_refl I) (v.mark_mono he fit u))
  have f := rk_sup_add_rk_inf I ((t.mark A).cell u)
  have g := rk_sup_add_rk_inf I ((t.mark B).cell u)
  rw [v.rk_cell ((mass_mono he).trans_lt fit) hu, vol] at f
  rw [v.rk_cell fit hu] at g
  unfold count k
  linarith only [s,f,g]

theorem frequency (B : Box L) (fit : B.mass < t.width) (x : ℝ) :
    t.count I u (B.shift x) = t.count I u B := by
  refine le_antisymm ?_ (shift_le c v sV unit hi hu B fit x)
  have back : (B.shift x).shift (-x) = B := by ext <;> simp
  simpa only [back] using shift_le c v sV unit hi hu (B.shift x) (by rwa [mass_shift]) (-x)

omit c v sV unit hi hu

/-- On informed calibrated tapes, marker–optic incidence determined
by anchor information. -/
theorem density {q : Probe L} [LengthComplete R.G] (c : t.Calibrated P s)
    (h : t.Informed q P s.good σ) (sV : s.Valid) (unit : UnitSeconds σ)
    (hi : t.Optic I) (hu : MeasurableSet u)
    (B : Box L) (fit : B.mass < t.width) :
    t.count I u B = B.mass * (t.info q u I / t.width) := by
  have a := h.sampleInc_limit hi fit .univ hu
  rw [h.info_univ] at a
  refine tendsto_nhds_unique a (((h.probe.sample_mass h.horizon B).mul
    (h.tendsto_optic hi hu)).congr' ?_)
  filter_upwards [h.reads fit] with i hread
  rw [sampleInc, Probe.total, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have k := hread p hp
  obtain ⟨ν,w⟩ := h.hours k.mem k.src
  rw [← w.rect_zero hi k .univ hu, h.places.weight k.mem, one_mul,
    show two 0 (-1) ⁻¹' (univ ×ˢ u) = (· (-1)) ⁻¹' u from Set.ext fun _ =>
      ⟨fun hx => hx.2, fun hx => ⟨trivial, hx⟩⟩, w.single hi _ hu,
    ← count, pitch, c.frequency h.valid sV unit hi hu _ k.src,
    Probe.sampleWeight, Probe.beta, div_mul_div_comm, count, anchor]

end Calibrated
end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
