module

public import OAI.NumberTheory.Langlands.SubMeasure
public import OAI.NumberTheory.Langlands.Displacement
public import OAI.NumberTheory.Langlands.PointRestrict
public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.Slice
public import OAI.NumberTheory.Langlands.PrimeDefs
public import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.ExplicitRational
import OAI.NumberTheory.Langlands.PrimeSummable
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
public section

/-! Finite-index transfer sum from a field subgroup, for the horizon proof. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Horizon

open TimeGroup _root_.MeasureTheory Set

variable {K : Type} [Group K] [TopologicalSpace K] {H : OpenSubgroup K}

/-- Conjugation by the inverse of a compact element. -/
@[expose] def con (k : K) (z : TimeGroup K) : TimeGroup K :=
  (1, k)⁻¹ * z * (1, k)

omit [TopologicalSpace K] in
@[simp] lemma con_fst (k : K) (z : TimeGroup K) : (con k z).1 = z.1 := by simp [con]

omit [TopologicalSpace K] in
lemma con_snd (k : K) (z : TimeGroup K) : (con k z).2 = k⁻¹ * z.2 * k := rfl

/-- Transfer sum (we won't need representative independence separately). -/
@[expose] def tr (H : OpenSubgroup K) (f : TimeGroup H → ℝ) (z : TimeGroup K) : ℝ :=
  ∑' r : K ⧸ H.toSubgroup, extend H f (con r.out z)

variable {f : TimeGroup H → ℝ}

lemma extend_eq_of_eq {G : Type} [Group G] [TopologicalSpace G]
    (q : K →ₜ* G) (hq : ∀ k, q k = 1 → k ∈ H)
    (hf : ∀ z y, map q (incl H z) = map q (incl H y) → f z = f y)
    (z y) (he : map q z = map q y) :
    extend H f z = extend H f y := by
  have hk : z.2 * y.2⁻¹ ∈ H := hq _ (by
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact congrArg Prod.snd he)
  by_cases hy : y.2 ∈ H
  · have hz : z.2 ∈ H := by simpa using H.mul_mem hk hy
    obtain ⟨_, rfl⟩ := (mem_range_incl H z).mpr hz
    obtain ⟨_, rfl⟩ := (mem_range_incl H y).mpr hy
    rw [extend_incl, extend_incl]
    exact hf _ _ he
  · have hz : z.2 ∉ H := fun hz => hy (by simpa using H.mul_mem (H.inv_mem hk) hz)
    rw [extend_eq_zero _ _ hy, extend_eq_zero _ _ hz]

lemma tr_eq {G : Type} [Group G] [TopologicalSpace G]
    (q : K →ₜ* G) (hq : ∀ k, q k = 1 → k ∈ H)
    (hf : ∀ z y, map q (incl H z) = map q (incl H y) → f z = f y)
    (z y) (he : map q z = map q y) :
    tr H f z = tr H f y :=
  tsum_congr fun _ => extend_eq_of_eq q hq hf _ _ (by simp only [con, map_mul, he])

variable [IsTopologicalGroup K]

private lemma continuous_ext (hf : Continuous f) : Continuous (extend H f) := by
  rw [continuous_def]
  intro s hs
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  by_cases h : z.2 ∈ H
  · obtain ⟨z, rfl⟩ := (mem_range_incl H z).mpr h
    refine ⟨_, ?_, (isOpenEmbedding_incl H).isOpenMap _ (hs.preimage hf),
      mem_image_of_mem _ (by simpa using hz)⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa
  · refine ⟨_, ?_, H.isClosed.isOpen_compl.preimage continuous_snd, h⟩
    intro x hx
    rw [mem_preimage, extend_eq_zero _ _ hx, ← extend_eq_zero H f h]
    exact hz

omit [IsTopologicalGroup K] in
private lemma support_ext_con (k : K) :
    Function.support (fun z => extend H f (con k z)) ⊆
      (Prod.fst '' tsupport f) ×ˢ univ := by
  intro z hz
  have hm : (con k z).2 ∈ H := by_contra fun h => hz (extend_eq_zero H f h)
  obtain ⟨x, hx⟩ := (mem_range_incl H _).mpr hm
  refine ⟨⟨x, subset_closure ?_, ?_⟩, trivial⟩
  · change extend H f (con k z) ≠ 0 at hz
    rwa [← hx, extend_incl] at hz
  · rw [← con_fst k z, ← hx]; rfl

variable [CompactSpace K]

lemma continuous_tr (hf : Continuous f) : Continuous (tr H f) := by
  let := Fintype.ofFinite (K ⧸ H.toSubgroup)
  unfold tr
  simp_rw [tsum_fintype]
  exact continuous_finsetSum _ fun i _ => (continuous_ext hf).comp (by unfold con; fun_prop)

lemma compactSupport_tr (hc : HasCompactSupport f) : HasCompactSupport (tr H f) := by
  refine .of_support_subset_isCompact ((hc.image continuous_fst).prod isCompact_univ) ?_
  intro z hz
  by_contra h
  apply hz
  unfold tr
  refine Eq.trans (tsum_congr ?_) tsum_zero
  intro r
  by_contra h'
  exact h (support_ext_con _ h')

lemma integral_tr [MeasurableSpace K] [BorelSpace K]
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫ z, tr H f z ∂kappa K = ∫ x, f x ∂kappa H := by
  let := Fintype.ofFinite (K ⧸ H.toSubgroup)
  unfold tr
  simp_rw [tsum_fintype]
  rw [integral_finsetSum, ← subMeasure_kappa H, integral_subMeasure]
  · rw [Subgroup.index, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun r _ => ?_
    let k : TimeGroup K := (1, r.out)
    exact (integral_mul_left_eq_self (fun z => extend H f (z * k)) k⁻¹).trans
      (integral_mul_right_eq_self _ k)
  · intro r _
    have hs := HasCompactSupport.of_support_subset_isCompact
      ((hc.image continuous_fst).prod isCompact_univ) (support_ext_con (f := f) r.out)
    exact ((continuous_ext hf).comp (by unfold con; fun_prop)).integrable_of_hasCompactSupport hs

end OAI.NumberTheory.Langlands.FundamentalCurve.Horizon

/-! Degree-one places and fixed cosets. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Horizon

open Multiplicative Set

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F]
  {p : Nat.Primes}

theorem rational_of_place {ι : ClosureHom ℚ F} {x : PlacePt K} {v : FinPlace F}
    (h : x.place ι = v) :
    x.rational = FinPlace.ratEquiv.symm v.p := by
  rw [← x.restrict_rational ι, h, ← v.restrict_rat]
  rfl

theorem exists_finite_place {x : PlacePt K} (hx : x.rational = FinPlace.ratEquiv.symm p)
    (ι : ClosureHom ℚ F) : ∃ v : FinPlace F, x.place ι = v ∧ v.p = p := by
  cases hv : x.place ι with
  | infinite =>
    rw [← x.restrict_rational ι, hv] at hx
    cases hx
  | finite v =>
    exact ⟨v, rfl, FinPlace.ratEquiv.symm.injective
      (Place.finite.inj ((rational_of_place hv).symm.trans hx))⟩

variable {ι : ClosureHom ℚ F}

/-- If time kernels act trivially on the field and this place has degree one,
then the **whole** stabilizer is in the field group. -/
theorem mem_KF_of_degree {x : PlacePt K} {v : FinPlace F}
    (hv : x.place ι = v) (hd : v.q = v.p.val)
    (hg : ∀ k, (1, k) ∈ x.D → k ∈ KF K ι)
    {z : TimeGroup K} (hz : z ∈ x.D) :
    z.2 ∈ KF K ι := by
  have ht := (x.rational_times _).mpr ⟨z, hz, rfl⟩
  have ht' : z.1.toAdd ∈ (x.place ι).times := by
    simpa [rational_of_place hv, hv, hd] using ht
  obtain ⟨y, hy, he⟩ := (x.place_times _ _).mp ht'
  let s := ZF.subtype K ι y
  have hm : z.2 * s.2⁻¹ ∈ KF K ι := hg _ (by
    rw [show (1, z.2 * s.2⁻¹) = z * s⁻¹ from Prod.ext
      (by simp [show s.1 = z.1 from he]) rfl]
    exact x.D.mul_mem hz (x.D.inv_mem hy))
  simpa using (KF K ι).mul_mem hm (show s.2 ∈ _ from y.2.2)

theorem degree_of_mem_KF {x : PlacePt K} {v : FinPlace F}
    (hv : x.place ι = v) {k : K}
    (hd : (ofAdd (Real.log (v.p : ℕ)), k) ∈ x.D) (hk : k ∈ KF K ι) :
    v.q = v.p.val := by
  let t := Real.log (v.p : ℕ)
  have ht : t ∈ (x.place ι).times :=
    (x.place_times _ _).mpr ⟨(ofAdd t, ⟨k, hk⟩), hd, rfl⟩
  rw [hv, Place.finite_times, AddSubgroup.mem_zmultiples_iff] at ht
  obtain ⟨n, hn⟩ := ht
  rw [zsmul_eq_mul] at hn
  have hq := Place.finite_period_pos v
  rw [Place.finite_period] at hq
  have ht : 0 < t := Real.log_pos (by exact_mod_cast v.p.property.one_lt)
  have hn1 : 1 ≤ n := (Int.add_one_le_iff (a := 0)).mpr (by
    exact_mod_cast pos_of_mul_pos_left (hn.symm ▸ ht) hq.le)
  apply le_antisymm _ v.p_le_q
  by_contra! h
  have hlt : t < Real.log v.q := Real.log_lt_log
    (by exact_mod_cast v.p.property.pos) (by exact_mod_cast h)
  exact hlt.not_ge (hn ▸ le_mul_of_one_le_left hq.le (by exact_mod_cast hn1))

local notation "Cos" => K ⧸ OpenSubgroup.toSubgroup (KF K ι)

/-- Representative. -/
@[expose] def rep (r : Cos) : TimeGroup K := (1, r.out)

/-- Place at a coset. -/
@[expose] def label (x : PlacePt K) (r : Cos) : Place F :=
  ((rep r)⁻¹ • x).place ι

theorem exists_label (ι : ClosureHom ℚ F) {x : PlacePt K} {v : FinPlace F}
    (hx : x.rational = FinPlace.ratEquiv.symm v.p) :
    ∃ r : K ⧸ (KF K ι).toSubgroup, label x r = v := by
  obtain ⟨y, hy⟩ := PlacePt.place_surjective K ι v
  obtain ⟨z, rfl⟩ := (y.rational_eq x).mp ((rational_of_place hy).trans hx.symm)
  let r : K ⧸ (KF K ι).toSubgroup := z.2
  have hk : r.out⁻¹ * z.2 ∈ KF K ι :=
    (QuotientGroup.eq (s := (KF K ι).toSubgroup)).mp (Quotient.out_eq r)
  let a := (rep r)⁻¹ * z
  refine ⟨r, ?_⟩
  rw [label, ← mul_smul]
  exact (y.place_smul ι (a.1, ⟨a.2, hk⟩)).trans hy

theorem unique_label {x : PlacePt K} {r s : Cos} {v : FinPlace F}
    (hr : label x r = v) (hs : label x s = v) (hd : v.q = v.p.val)
    (hg : goodPrime K (FinPlace.ratEquiv.symm v.p) (KF K ι)) : r = s := by
  let y := (rep r)⁻¹ • x
  obtain ⟨a, ha⟩ := (PlacePt.place_eq_place ..).mp (hr.trans hs.symm)
  let b := ZF.subtype K ι a
  have hz : (rep r)⁻¹ * rep s * b ∈ y.D := by
    change _ • y = y
    rw [mul_smul, show b • y = _ from ha, mul_smul, smul_inv_smul]
  have hm : r.out⁻¹ * s.out * b.2 ∈ KF K ι :=
    mem_KF_of_degree hr hd (hg y (rational_of_place hr)) hz
  have he : (r.out : Cos) = s.out :=
    QuotientGroup.eq.mpr (by
      simpa using (KF K ι).mul_mem hm ((KF K ι).inv_mem (show b.2 ∈ _ from a.2.2)))
  simpa using he

end OAI.NumberTheory.Langlands.FundamentalCurve.Horizon

/-! Transfer at one rational prime. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Horizon

open TimeGroup Multiplicative Set

/-- Degree-one places above p. -/
@[expose] def above (F : Type) [Field F] [NumberField F] (p : Nat.Primes) :
    Set (FinPlace F) :=
  {v | v.p = p ∧ v.q = v.p.val}

@[expose] def pan {G : Type} (t : ℝ) (z : TimeGroup G) : TimeGroup G :=
  (ofAdd (z.1.toAdd - t), z.2)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {p : Nat.Primes}

local notation "Cos" => K ⧸ OpenSubgroup.toSubgroup (KF K ι)

private theorem sum_label {x : PlacePt K} (hx : x.rational = FinPlace.ratEquiv.symm p)
    (hg : goodPrime K (FinPlace.ratEquiv.symm p) (KF K ι))
    (a : Cos → ℝ) (b : FinPlace F → ℝ)
    (hab : ∀ r : Cos, ∀ v : FinPlace F, label x r = v →
      (v.q = v.p.val → a r = b v) ∧ (v.q ≠ v.p.val → a r = 0)) :
    ∑' r, a r = ∑' v : above F p, b v := by
  have hex (v : above F p) : ∃ r : Cos, label x r = (v.1 : Place F) :=
    exists_label ι (v.2.1.symm ▸ hx)
  choose r hr using hex
  have hinj : Function.Injective r := by
    intro u v he
    exact Subtype.ext (Place.finite.inj (by rw [← hr, ← hr, he]))
  rw [← hinj.tsum_eq]
  · exact tsum_congr fun v => (hab _ _ (hr v)).1 v.2.2
  · intro s hs
    obtain ⟨v, hv, hp⟩ := exists_finite_place
      ((x.rational_smul (rep s)⁻¹).trans hx) ι
    have hd : v.q = v.p.val := by_contra fun h => hs ((hab _ _ hv).2 h)
    exact ⟨⟨v, hp, hd⟩, unique_label (hr _) hv hd (by rwa [hp])⟩

variable (t : ℝ) {G : Type} [Group G] [TopologicalSpace G]
  (q : K →ₜ* G) {f : ZF K ι → ℝ}
  (hf : ∀ z y, map q (incl (KF K ι) z) = map q (incl (KF K ι) y) → f z = f y)
  (hcen : ∀ a b, f (a * b * a⁻¹) = f b)

include hf hcen

private theorem frob_value {y : PlacePt K} {v : FinPlace F}
    (hy : y.place ι = v) (hd : v.q = v.p.val)
    (hg : goodPrime K (FinPlace.ratEquiv.symm v.p) {k | q k = 1})
    (hq : ∀ k, q k = 1 → k ∈ (KF K ι))
    {k} (hk : (ofAdd (logPrime v.p), k) ∈ y.D)
    {z} (hz : z ∈ frobs K ι v) :
    extend (KF K ι) f (ofAdd (logPrime v.p - t), k) = f (pan t z) := by
  obtain ⟨u, hu⟩ := exists_conj_mem_DF hz hy
  let a : ZF K ι := (1, u)
  let w := incl (KF K ι) (a * z * a⁻¹)
  have ht : z.1 = ofAdd (logPrime v.p) := by
    have h := hz.1
    rw [hd] at h
    exact h
  have hw : (ofAdd (logPrime v.p), w.2) = w :=
    Prod.ext (by change _ = ((1, u) * z * (1, u)⁻¹).1; simp [ht]) rfl
  rw [← hcen a, ← extend_incl (KF K ι) f]
  refine extend_eq_of_eq q hq hf _ _ (Prod.ext ?_ ?_)
  · change ofAdd (logPrime v.p - t) = (a * pan t z * a⁻¹).1
    simp [a, pan, ht]
  · exact hg.eq (rational_of_place hy) hk (show (ofAdd _, w.2) ∈ y.D from hw.symm ▸ hu)

/-- At a good prime, transfer evaluated at any absolute Frobenius is
the sum at degree-one places. -/
theorem tr_eq_sum {x : PlacePt K} (hx : x.rational = FinPlace.ratEquiv.symm p)
    (hg : goodPrime K (FinPlace.ratEquiv.symm p) {k | q k = 1})
    (hq : ∀ k, q k = 1 → k ∈ (KF K ι))
    {k} (hk : (ofAdd (logPrime p), k) ∈ x.D)
    (z : FinPlace F → ZF K ι) (hz : ∀ v ∈ above F p, z v ∈ frobs K ι v) :
    tr (KF K ι) f (ofAdd (logPrime p - t), k) =
    ∑' v : above F p, f (pan t (z v)) := by
  refine sum_label hx (fun y hy k hk => hq _ (hg y hy k hk))
    (fun r => extend (KF K ι) f (con r.out (ofAdd (logPrime p - t), k)))
    (fun v => f (pan t (z v))) ?_
  intro r v hv
  have hp := (rational_of_place hv).symm.trans ((x.rational_smul _).trans hx)
  obtain rfl := FinPlace.ratEquiv.symm.injective (Place.finite.inj hp)
  let k' := r.out⁻¹ * k * r.out
  have he (t') : con r.out (t', k) = (t', k') :=
    Prod.ext (con_fst ..) rfl
  have hk' : (ofAdd (logPrime v.p), k') ∈ ((rep r)⁻¹ • x).D := by
    rw [← he]
    rw [PlacePt.mem_D] at *
    change ((rep r)⁻¹ * _ * rep r) • _ = _
    rw [mul_smul, smul_inv_smul, mul_smul, hk]
  rw [he]
  exact ⟨fun hd => frob_value t q hf hcen hv hd hg hq hk' (hz v ⟨rfl, hd⟩),
    fun hd => extend_eq_zero _ _ fun h => hd (degree_of_mem_KF hv hk' h)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Horizon

/-! Horizon sums over a field's places, and discarding higher degrees. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Horizon

open TimeGroup Set _root_.Filter Topology _root_.MeasureTheory ArithmeticIntersections

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {z : FinPlace F → ZF K ι} {f : ZF K ι → ℝ}

@[expose] def weight (v : FinPlace F) : ℝ := Real.log v.q / v.q

lemma weight_pos (v : FinPlace F) : 0 < weight v :=
  div_pos v.logNorm_pos (by exact_mod_cast v.q_pos)

@[expose] def first (F : Type) [Field F] [NumberField F] : Set (FinPlace F) :=
  {v | v.q = v.p.val}

section

private def smaller (p : Nat.Primes) : ℝ :=
  primeWeight (p, 1) * Real.exp (-(3/2) * primeTime (p, 1))

private lemma smaller_pos (p : Nat.Primes) : 0 < smaller p :=
  mul_pos (primeWeight_pos _) (Real.exp_pos _)

private lemma summable_cost (F : Type) [Field F] [NumberField F] :
    Summable (fun v : FinPlace F => (v.resDeg : ℝ) * smaller v.p) := by
  have hs : Summable smaller :=
    (summable_primeWeight_exp (σ := 3/2) (by norm_num)).comp_injective
      (show Function.Injective (fun p : Nat.Primes => (p, (1 : ℕ+))) from
        fun _ _ h => (Prod.mk.inj h).1)
  refine summable_of_sum_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (smaller_pos _).le)
    (c := Module.finrank ℚ F * ∑' p, smaller p) ?_
  intro s
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ v ∈ s, v.p ∈ s.image FinPlace.p from fun v hv => Finset.mem_image_of_mem _ hv)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (s.image FinPlace.p) (fun p _ => (smaller_pos p).le)) (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have he (v) (hv : v ∈ s.filter (fun v => v.p = p)) : v.p = p :=
    (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl (fun v hv =>
    congrArg (fun p => (v.resDeg : ℝ) * smaller p) (he v hv)), ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (smaller_pos p).le
  norm_cast
  refine le_trans ?_ (FinPlace.sum_resDeg_le F p)
  exact Finset.sum_le_sum_of_subset
    (fun v hv => (FinPlace.mem_placesOver _ _).mpr (he v hv))

private lemma weight_le {v : FinPlace F} (hv : v ∉ first F) :
    weight v ≤ (v.resDeg : ℝ) * smaller v.p := by
  have hd : 2 ≤ (v.resDeg : ℝ) := by
    have h₁ := v.resDeg_pos
    have h₂ : v.resDeg ≠ 1 := fun h => hv (by
      change v.q = v.p.val
      rw [v.q_eq, h, pow_one])
    exact_mod_cast (show 2 ≤ v.resDeg by omega)
  rw [smaller, primeWeight, primeTime_one, mul_assoc (logPrime _), ← Real.exp_add,
    ← mul_assoc, ← v.logNorm_eq]
  have hw : weight v = v.logNorm * Real.exp (-v.logNorm) := by
    rw [Real.exp_neg, v.exp_logNorm, ← div_eq_mul_inv]
    rfl
  rw [hw]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) v.logNorm_pos.le
  rw [v.logNorm_eq]
  linarith [mul_le_mul_of_nonneg_right hd (logPrime_pos v.p).le]

/-- Omitted places have summable weights. -/
lemma summable_weight {S : Set (FinPlace F)} (hS : S ∈ degreeOne F) :
    Summable (fun v : ↥(Sᶜ) => weight v.val) := by
  refine ((summable_cost F).comp_injective
    (Subtype.val_injective (p := (· ∈ Sᶜ)))).of_norm_bounded_eventually ?_
  have hs := eventually_degreeOne_iff.mp (show ∀ᶠ v in degreeOne F, v ∈ S from hS)
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually hs] with v hv
  rw [Real.norm_of_nonneg (weight_pos _).le]
  exact weight_le (fun he => v.property (hv he))

end

variable (z f)

/-- Weighted sum at first-degree places. -/
@[expose] def avg (t : ℝ) : ℝ :=
  ∑' v : first F, weight v.val * f (pan t (z v))

variable {z f} (hz : ∀ v, z v ∈ frobs K ι v)
include hz

lemma summable (hc : HasCompactSupport f) (t : ℝ) :
    Summable (fun v => weight v * f (pan t (z v))) := by
  obtain ⟨C, hC⟩ := exists_time_bound hc
  apply summable_of_hasFiniteSupport
  rw [Function.HasFiniteSupport, ← compl_compl (Function.support _), ← mem_cofinite]
  have ht : Tendsto (fun v : FinPlace F => Real.log v.q) cofinite atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp FinPlace.tendsto_q_cofinite)
  filter_upwards [ht.eventually (eventually_gt_atTop (t + C))] with v hv
  intro h
  have hb := (abs_le.mp (hC _ (right_ne_zero_of_mul h))).2
  change (z v).1.toAdd - t ≤ C at hb
  rw [(hz v).1] at hb
  exact hv.not_ge (by linarith)

lemma avg_mono (hc : HasCompactSupport f) {g : ZF K ι → ℝ}
    (hg : HasCompactSupport g) (h : f ≤ g) (t : ℝ) :
    avg z f t ≤ avg z g t :=
  ((summable hz hc t).subtype _).tsum_le_tsum
    (fun _ => mul_le_mul_of_nonneg_left (h _) (weight_pos _).le)
    ((summable hz hg t).subtype _)

omit hz [Stabilizers K] in
lemma avg_neg (z : FinPlace F → ZF K ι) (f : ZF K ι → ℝ) (t : ℝ) :
    avg z (-f) t = -avg z f t := by simp [avg, tsum_neg]

omit hz [Stabilizers K] in
private lemma tendsto_compl {S : Set (FinPlace F)} (hS : S ∈ degreeOne F)
    (z : FinPlace F → ZF K ι) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun t => ∑' v : ↥(Sᶜ), weight v.val * f (pan t (z v))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_time_bound hc
  obtain ⟨B, hB⟩ := hf.bounded_above_of_compact_support hc
  rw [← show (∑' _ : ↥(Sᶜ), (0 : ℝ)) = 0 from tsum_zero]
  refine tendsto_tsum_of_dominated_convergence ((summable_weight hS).mul_right B) ?_
    (Eventually.of_forall fun t v => ?_)
  · intro v
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ((z v).1.toAdd + C)] with t ht
    symm
    by_contra h
    have hb := (abs_le.mp (hC _ (right_ne_zero_of_mul h))).1
    change -C ≤ (z v).1.toAdd - t at hb
    linarith
  · rw [norm_mul, Real.norm_of_nonneg (weight_pos _).le]
    exact mul_le_mul_of_nonneg_left (hB _) (weight_pos _).le

theorem tendsto_of_avg {S : Set (FinPlace F)} (hS : S ∈ degreeOne F)
    (hf : Continuous f) (hc : HasCompactSupport f)
    {L : ℝ} (h : Tendsto (avg z f) atTop (𝓝 L)) :
    Tendsto (fun t => ∑' v : S, weight v.val * f (pan t (z v))) atTop (𝓝 L) := by
  have hm : first F ∈ degreeOne F := eventually_degreeOne
  have ht := (h.add (tendsto_compl hm z hf hc)).sub (tendsto_compl hS z hf hc)
  rw [add_zero, sub_zero] at ht
  refine ht.congr (fun t => ?_)
  rw [avg, (summable hz hc t).tsum_subtype_add_tsum_subtype_compl, sub_eq_iff_eq_add,
    (summable hz hc t).tsum_subtype_add_tsum_subtype_compl]

theorem avg_eq (hc : HasCompactSupport f) (t : ℝ) :
    avg z f t = ∑' p, deltaPrime p * ∑' v : above F p, f (pan t (z v)) := by
  let m : first F → Nat.Primes := fun v => v.1.p
  refine (((summable hz hc t).subtype (first F)).hasSum.tsum_fiberwise m).tsum_eq.symm.trans ?_
  apply tsum_congr
  intro p
  let e : (m ⁻¹' {p}) ≃ above F p :=
    ⟨fun v => ⟨v.1.1, v.2, v.1.2⟩, fun v => ⟨⟨v, v.2.2⟩, v.2.1⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← tsum_mul_left, ← e.tsum_eq]
  refine tsum_congr (fun v => ?_)
  have hd : v.1.1.q = p.val :=
    (show v.1.1.q = v.1.1.p.val from v.1.2).trans
      (congrArg (fun p : Nat.Primes => p.val) v.2)
  change weight v.1.1 * _ = _
  rw [weight, hd]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Horizon
