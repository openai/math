module

public import Mathlib.Analysis.Complex.Polynomial.Basic

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# Elliptic function uniqueness; ℘ uniformization

We build on Mathlib's `PeriodPair` and Weierstrass functions, writing
`℘[L]` for the function and `℘'[L]` for its derivative.
Away from the lattice these give a point on the nonsingular cubic with
coefficients `L.g₂` and `L.g₃`. Here we show that all finite points occur
(`cubic_surj`), uniquely modulo the lattice (`cubic_inj`), and that
the coefficients recover the lattice (`lattice_ext`). We also give the
homothety formulas.

For this and later use we give a convenient form of the elliptic Liouville
principle, tolerant of junk values at removable singularities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology PeriodPair

variable {f g : ℂ → ℂ} {x y z : ℂ} {L M : PeriodPair}

/-- Extends holomorphically across `x`. -/
def ExtHol (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ g, AnalyticAt ℂ g x ∧ f =ᶠ[𝓝[≠] x] g

def fill (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  limUnder (𝓝[≠] x) f

lemma fill_of_eq (hg : ContinuousAt g x) (h : f =ᶠ[𝓝[≠] x] g) :
    fill f x = g x :=
  ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm).limUnder_eq

lemma fill_apply (h : ContinuousAt f x) : fill f x = f x :=
  fill_of_eq h .rfl

namespace ExtHol

lemma analytic (h : AnalyticAt ℂ f x) : ExtHol f x := ⟨_, h, .rfl⟩

lemma congr (hf : ExtHol f x) (h : f =ᶠ[𝓝[≠] x] g) : ExtHol g x :=
  let ⟨_, ha, he⟩ := hf; ⟨_, ha, h.symm.trans he⟩

lemma fill_eq (hf : ExtHol f x) : fill f =ᶠ[𝓝[≠] x] f := by
  obtain ⟨g, hg, e⟩ := hf
  filter_upwards [eventually_nhdsNE_eventually_nhds_iff.mpr e, e,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with y ey hy hay
  rw [hy]
  exact fill_of_eq hay.continuousAt (ey.filter_mono nhdsWithin_le_nhds)

lemma hol (hf : ExtHol f x) : AnalyticAt ℂ (fill f) x := by
  obtain ⟨g, hg, e⟩ := id hf
  exact hg.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hf.fill_eq.trans e)
    (fill_of_eq hg.continuousAt e)).symm

lemma add (hf : ExtHol f x) (hg : ExtHol g x) : ExtHol (fun t => f t + g t) x :=
  ⟨_, hf.hol.add hg.hol, hf.fill_eq.symm.add hg.fill_eq.symm⟩

lemma sub (hf : ExtHol f x) (hg : ExtHol g x) : ExtHol (fun t => f t - g t) x :=
  ⟨_, hf.hol.sub hg.hol, hf.fill_eq.symm.sub hg.fill_eq.symm⟩

lemma mul (hf : ExtHol f x) (hg : ExtHol g x) : ExtHol (fun t => f t * g t) x :=
  ⟨_, hf.hol.mul hg.hol, hf.fill_eq.symm.mul hg.fill_eq.symm⟩

lemma comp (hf : ExtHol f (g x)) (hg : AnalyticAt ℂ g x)
    (h : Tendsto g (𝓝[≠] x) (𝓝[≠] g x)) :
    ExtHol (fun t => f (g t)) x :=
  ⟨_, hf.hol.comp hg, hf.fill_eq.symm.comp_tendsto h⟩

end ExtHol

lemma punct_inj (hf : ContinuousAt f x) (hi : Function.Injective f) :
    Tendsto f (𝓝[≠] x) (𝓝[≠] f x) :=
  hf.continuousWithinAt.tendsto_nhdsWithin fun _ h => hi.ne h

lemma punct_add (x y : ℂ) : Tendsto (· + y) (𝓝[≠] x) (𝓝[≠] (x+y)) :=
  punct_inj (by fun_prop) (add_left_injective y)

lemma punct_sub (x y : ℂ) : Tendsto (· - y) (𝓝[≠] x) (𝓝[≠] (x-y)) :=
  punct_add x (-y)

/-- Period equation holds up to discrete failures. -/
def Per (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ x, (fun y => f (y + z)) =ᶠ[𝓝[≠] x] f

namespace Per

lemma of_periodic (h : Function.Periodic f z) : Per f z := fun _ => .of_forall h

lemma add (hx : Per f x) (hy : Per f y) : Per f (x+y) := by
  intro t
  simp_rw [← add_assoc]
  exact ((hy _).comp_tendsto (punct_add t x)).trans (hx t)

lemma neg (hz : Per f z) : Per f (-z) := by
  intro t
  filter_upwards [(punct_add t (-z)).eventually (hz _)] with u hu
  simpa using hu.symm

lemma lattice (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂) {w} (hw : w ∈ L.lattice) : Per f w :=
  let S : AddSubgroup ℂ := {
    carrier := {w | Per f w}
    zero_mem' := of_periodic (by simp [Function.Periodic])
    add_mem' := add
    neg_mem' := neg
  }
  have h : L.lattice ≤ S.toIntSubmodule :=
    Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨h₁,h₂⟩)
  h hw

lemma translate (h : Per f z) (hx : ExtHol f (x+z)) : ExtHol f x :=
  (hx.comp (g := (· + z)) (by fun_prop) (punct_add x z)).congr (h x)

lemma fill_periodic (h : Per f z) (hf : ∀ x, ExtHol f x) : Function.Periodic (fill f) z :=
  fun t => (fill_of_eq ((hf _).hol.continuousAt.comp (by fun_prop))
    ((h t).symm.trans ((hf _).fill_eq.symm.comp_tendsto (punct_add t z)))).symm

end Per

/-- An entire elliptic function is constant (removable singularities allowed). -/
lemma elliptic_const (L : PeriodPair) (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂)
    (hf : ∀ x, ExtHol f x) (x y) : fill f x = fill f y := by
  have hd : Differentiable ℂ (fill f) := fun z => (hf z).hol.differentiableAt
  exact hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous fun t _ hz =>
      (Per.lattice h₁ h₂ hz).fill_periodic hf t).isBounded x y

lemma ext_lattice (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂) (h0 : ExtHol f 0)
    (h : ∀ x, x ∉ L.lattice → ExtHol f x) (x) : ExtHol f x := by
  by_cases hx : x ∈ L.lattice
  · exact (Per.lattice h₁ h₂ hx).neg.translate (by simpa using h0)
  · exact h x hx

/-! ### The Weierstrass function -/

lemma off_lat (h : x ∉ L.lattice) : ∀ᶠ t in 𝓝 x, t ∉ L.lattice :=
  L.isClosed_lattice.isOpen_compl.mem_nhds h

lemma punct_off (L : PeriodPair) (x : ℂ) : ∀ᶠ t in 𝓝[≠] x, t ∉ L.lattice := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds x] with y hy hne hmem
  exact hy ⟨hmem,hne⟩

lemma ana_X (h : x ∉ L.lattice) : AnalyticAt ℂ ℘[L] x :=
  L.analyticOnNhd_weierstrassP x h

lemma ana_Y (h : x ∉ L.lattice) : AnalyticAt ℂ ℘'[L] x :=
  L.analyticOnNhd_derivWeierstrassP x h

lemma deriv_X (h : x ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] x) x := by
  simpa using (ana_X h).differentiableAt.hasDerivAt

lemma expand_X (L : PeriodPair) (z : ℂ) : ℘[L] z = L.weierstrassPExcept 0 z + 1 / z^2 := by
  simpa using (L.weierstrassPExcept_add 0 z).symm

lemma expand_Y (L : PeriodPair) (z : ℂ) : ℘'[L] z = L.derivWeierstrassPExcept 0 z - 2 / z^3 := by
  simpa using (L.derivWeierstrassPExcept_sub 0 z).symm

lemma per_X (h : z ∈ L.lattice) : Function.Periodic ℘[L] z :=
  L.periodic_weierstrassP ⟨_, h⟩

lemma per_Y (h : z ∈ L.lattice) : Function.Periodic ℘'[L] z :=
  L.periodic_derivWeierstrassP ⟨_, h⟩

lemma meromorphic_id (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[𝓝[≠] x] g) (z) : f =ᶠ[𝓝[≠] z] g := by
  rw [eventuallyEq_iff_sub] at h ⊢
  have h := (meromorphicOrderAt_eq_top_iff (f := f - g)).mpr h
  exact (meromorphicOrderAt_eq_top_iff (f := f - g)).mp <|
    not_not.mp fun hn => (hf.sub hg).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ z) (Set.mem_univ x) hn h

lemma pole_X (h : x ∈ L.lattice) : ¬ ExtHol ℘[L] x := by
  rintro ⟨g,hg,e⟩
  have : 0 ≤ meromorphicOrderAt ℘[L] x := by
    rw [meromorphicOrderAt_congr e]
    exact hg.meromorphicOrderAt_nonneg
  rw [L.order_weierstrassP x h] at this
  exact (by decide : ¬ (0 : WithTop ℤ) ≤ -2) this

lemma surj_X (L : PeriodPair) (c : ℂ) : ∃ z, z ∉ L.lattice ∧ ℘[L] z = c := by
  by_contra! h
  let f z := 1 / (℘[L] z - c)
  have hp z (hz : z ∈ L.lattice) : Per f z :=
    .of_periodic fun t => by simp only [f, per_X hz t]
  have h₁ := hp _ L.ω₁_mem_lattice
  have h₂ := hp _ L.ω₂_mem_lattice
  have hf z (hz : z ∉ L.lattice) : AnalyticAt ℂ f z :=
    analyticAt_const.div ((ana_X hz).sub analyticAt_const) (sub_ne_zero.mpr (h z hz))
  let g z := z^2 / (1 + z^2 * (L.weierstrassPExcept 0 z - c))
  have hg : AnalyticAt ℂ g 0 := by
    unfold g
    have := L.analyticAt_weierstrassPExcept 0
    fun_prop (disch := simp)
  have e : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    change z ≠ 0 at hz
    have he : 1 + z^2 * (L.weierstrassPExcept 0 z - c) = z^2 * (℘[L] z - c) := by
      rw [expand_X]; field_simp; ring
    rw [show f z = 1 / (℘[L] z - c) from rfl,
      ← mul_div_mul_left _ _ (pow_ne_zero 2 hz), ← he, mul_one]
  obtain ⟨z,hz⟩ := (punct_off L 0).exists
  have he := elliptic_const L h₁ h₂
    (ext_lattice (L:=L) h₁ h₂ ⟨g,hg,e⟩ fun t ht => .analytic (hf t ht)) z 0
  rw [fill_of_eq hg.continuousAt e, fill_apply (hf z hz).continuousAt] at he
  simp [f,g,sub_ne_zero.mpr (h z hz)] at he

lemma cubic_surj (L : PeriodPair) (h : y^2 = 4*x^3 - L.g₂*x - L.g₃) :
    ∃ z, z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y := by
  obtain ⟨z,hz,rfl⟩ := surj_X L x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((L.derivWeierstrassP_sq z hz).trans h.symm)
      with he | he
  · exact ⟨z, hz, rfl, he⟩
  · exact ⟨-z, by simpa, L.weierstrassP_neg z, by rw [derivWeierstrassP_neg, he, neg_neg]⟩

lemma punct_Y (L : PeriodPair) (x : ℂ) : ∀ᶠ t in 𝓝[≠] x, ℘'[L] t ≠ 0 := by
  refine (L.meromorphic_derivWeierstrassP x).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro h
  have hc c : 0 = 4*c^3 - L.g₂*c - L.g₃ := by
    obtain ⟨z,hz,rfl⟩ := surj_X L c
    rw [← L.derivWeierstrassP_sq z hz, ← fill_apply (ana_Y hz).continuousAt]
    have e := meromorphic_id L.meromorphic_derivWeierstrassP
      (hg := show Meromorphic (fun _ => (0 : ℂ)) from fun _ => analyticAt_const.meromorphicAt) h z
    rw [fill_of_eq continuousAt_const e]; norm_num
  have : (0 : ℂ) = 24 := by linear_combination hc 2 - 2 * hc 1 + hc 0
  norm_num at this

lemma deriv_Y (h : x ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] x ^ 2 - L.g₂ / 2) x := by
  suffices e : deriv ℘'[L] x = 6 * ℘[L] x ^ 2 - L.g₂ / 2 by
    rw [← e]
    exact (ana_Y h).differentiableAt.hasDerivAt
  rw [← fill_apply (ana_Y h).deriv.continuousAt]
  refine fill_of_eq (g := fun z => 6 * ℘[L] z ^ 2 - L.g₂ / 2) ?_ ?_
  · have := (ana_X h).continuousAt; fun_prop
  filter_upwards [punct_off L x, punct_Y L x] with z hz hn
  have dx := deriv_X hz
  have hc := (((dx.pow 3).const_mul 4).sub (dx.const_mul L.g₂)).sub_const L.g₃
  have e := ((ana_Y hz).differentiableAt.hasDerivAt.pow 2).unique
    (hc.congr_of_eventuallyEq ((off_lat hz).mono (fun t ht => L.derivWeierstrassP_sq t ht)))
  norm_num at e
  apply mul_left_cancel₀ hn
  linear_combination e / 2

private lemma linear_ode {h : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hh : AnalyticAt ℂ h x) (ef : f x = 0) (eg : g x = 0)
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t ∧ HasDerivAt g (f t * h t) t) :
    f =ᶠ[𝓝 x] 0 := by
  have df : deriv f =ᶠ[𝓝 x] g := hd.mono fun _ ht => ht.1.deriv
  have dg : deriv g =ᶠ[𝓝 x] f * h := hd.mono fun _ ht => ht.2.deriv
  have af := hf.analyticOrderAt_deriv_add_one
  have ag := hg.analyticOrderAt_deriv_add_one
  simp only [ef, eg, sub_zero] at af ag
  rw [analyticOrderAt_congr df] at af
  rw [analyticOrderAt_congr dg, analyticOrderAt_mul hf hh] at ag
  have e : analyticOrderAt f x + (analyticOrderAt h x + 1 + 1) =
      analyticOrderAt f x + 0 := by rw [← add_assoc, ← add_assoc, ag, af, add_zero]
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  have := ENat.add_right_injective_of_ne_top hn e
  simp at this

private lemma compare_lat (he : L.g₂ = M.g₂) (hx : x ∉ L.lattice) (hy : y ∉ M.lattice)
    (e : ℘[L] x = ℘[M] y) (d : ℘'[L] x = ℘'[M] y)
    (hz : z ∈ L.lattice) : z + (y-x) ∈ M.lattice := by
  obtain ⟨a,rfl⟩ : ∃ a, y = x+a := ⟨y-x, by abel⟩
  rw [add_sub_cancel_left]
  have add (t : ℂ) : AnalyticAt ℂ (· + a) t := by fun_prop
  have eq : ℘[L] =ᶠ[𝓝 x] fun t => ℘[M] (t+a) := by
    rw [eventuallyEq_iff_sub]
    have h := (ana_X hy).fun_comp (f := (· + a)) (add x)
    refine linear_ode ((ana_X hx).sub h)
      ((ana_Y hx).sub ((ana_Y hy).fun_comp (f := (· + a)) (add x)))
      (((ana_X hx).add h).mul (analyticAt_const (v := (6 : ℂ))))
      (sub_eq_zero.mpr e) (sub_eq_zero.mpr d) ?_
    filter_upwards [off_lat hx, (add x).continuousAt.eventually (off_lat hy)] with t ht ha
    refine ⟨(deriv_X ht).sub ((deriv_X ha).comp_add_const t a), ?_⟩
    convert! (deriv_Y ht).sub ((deriv_Y ha).comp_add_const t a) using 1
    simp [he]
    ring
  have hm : Meromorphic (fun t => ℘[M] (t+a)) :=
    fun _ => (M.meromorphic_weierstrassP _).comp_analyticAt (add _)
  by_contra hn
  exact pole_X hz ⟨_, (ana_X hn).fun_comp (f := (· + a)) (add z),
    meromorphic_id L.meromorphic_weierstrassP hm (eq.filter_mono nhdsWithin_le_nhds) z⟩

lemma lattice_ext (he : L.g₂ = M.g₂) (hd : L.g₃ = M.g₃) : L.lattice = M.lattice := by
  suffices ∀ {L M : PeriodPair}, L.g₂ = M.g₂ → L.g₃ = M.g₃ → L.lattice ≤ M.lattice from
    le_antisymm (this he hd) (this he.symm hd.symm)
  intro L M he hd z hz
  obtain ⟨x,hx⟩ := (punct_off L 0).exists
  have h := L.derivWeierstrassP_sq _ hx
  rw [he, hd] at h
  obtain ⟨y,hy,e,d⟩ := cubic_surj M h
  simpa using M.lattice.sub_mem (compare_lat he hx hy e.symm d.symm hz)
    (compare_lat he hx hy e.symm d.symm L.lattice.zero_mem)

lemma cubic_inj (hx : x ∉ L.lattice) (hy : y ∉ L.lattice)
    (e : ℘[L] x = ℘[L] y) (d : ℘'[L] x = ℘'[L] y) :
    x - y ∈ L.lattice := by
  simpa using compare_lat rfl hy hx e.symm d.symm L.lattice.zero_mem

lemma X_eq (h : x-y ∈ L.lattice) : ℘[L] x = ℘[L] y := by
  simpa using (per_X h).sub_eq x |>.symm

lemma Y_eq (h : x-y ∈ L.lattice) : ℘'[L] x = ℘'[L] y := by
  simpa using (per_Y h).sub_eq x |>.symm

lemma X_eq_iff (hx : x ∉ L.lattice) (hy : y ∉ L.lattice) :
    ℘[L] x = ℘[L] y ↔ x-y ∈ L.lattice ∨ x+y ∈ L.lattice := by
  refine ⟨fun e => ?_, ?_⟩
  · have he : ℘'[L] x ^ 2 = ℘'[L] y ^ 2 := by
      rw [L.derivWeierstrassP_sq _ hx, L.derivWeierstrassP_sq _ hy, e]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with d | d
    · exact .inl (cubic_inj hx hy e d)
    · right
      rw [← sub_neg_eq_add]
      exact cubic_inj hx (by simpa) (by rw [L.weierstrassP_neg, e])
        (by rw [L.derivWeierstrassP_neg, d])
  · rintro (h | h)
    · exact X_eq h
    · rw [← L.weierstrassP_neg y]
      exact X_eq (by simpa)

lemma Y_zero (L : PeriodPair) (z : ℂ) : ℘'[L] z = 0 ↔ 2*z ∈ L.lattice := by
  rw [two_mul, ← sub_neg_eq_add, ← CharZero.eq_neg_self_iff, ← L.derivWeierstrassP_neg]
  refine ⟨fun d => ?_, Y_eq⟩
  by_cases h : z ∈ L.lattice
  · exact sub_mem h (neg_mem h)
  · exact cubic_inj h (by simpa) (L.weierstrassP_neg z).symm d

/-! ### Scaling lattices -/

/-- Multiplication by `a` identifies the lattices of `L` and `M`. -/
structure LatticeScale (L M : PeriodPair) (a : ℂ) : Prop where
  ne : a ≠ 0
  mem (z : ℂ) : a*z ∈ M.lattice ↔ z ∈ L.lattice

variable {a : ℂ}

def scalePair (L : PeriodPair) (a : ℂ) (ha : a ≠ 0) : PeriodPair where
  ω₁ := a*L.ω₁
  ω₂ := a*L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro r s h
    refine LinearIndependent.pair_iff.mp L.indep r s ?_
    simp only [Complex.real_smul] at h ⊢
    apply mul_left_cancel₀ ha
    linear_combination h

lemma scalePair_scale (L : PeriodPair) (a : ℂ) (ha : a ≠ 0) :
    LatticeScale L (scalePair L a ha) a where
  ne := ha
  mem z := by
    rw [mem_lattice, mem_lattice]
    refine exists_congr fun m => exists_congr fun n => ?_
    simpa only [scalePair, mul_add, mul_left_comm a] using
      (mul_right_inj' ha (b := (m:ℂ)*L.ω₁ + n*L.ω₂) (c := z))

namespace LatticeScale

lemma of_eq (h : L.lattice = M.lattice) : LatticeScale L M 1 :=
  ⟨one_ne_zero, fun _ => by rw [one_mul,h]⟩

lemma inv (s : LatticeScale L M a) : LatticeScale M L a⁻¹ :=
  ⟨inv_ne_zero s.ne, fun z => by rw [← s.mem, mul_inv_cancel_left₀ s.ne]⟩

lemma trans {N b} (s : LatticeScale L M a) (t : LatticeScale M N b) :
    LatticeScale L N (b*a) :=
  ⟨mul_ne_zero t.ne s.ne, fun z => by rw [mul_assoc, t.mem, s.mem]⟩

def equiv (s : LatticeScale L M a) : L.lattice ≃ M.lattice :=
  (Equiv.mulLeft₀ a s.ne).subtypeEquiv (fun z => (s.mem z).symm)

lemma equiv_coe (s : LatticeScale L M a) (z : L.lattice) :
    (s.equiv z : ℂ) = a*z := rfl

lemma X (s : LatticeScale L M a) (z : ℂ) : ℘[M] (a*z) = ℘[L] z / a^2 := by
  unfold weierstrassP
  rw [← s.equiv.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [s.equiv_coe, ← mul_sub]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

lemma Y (s : LatticeScale L M a) (z : ℂ) : ℘'[M] (a*z) = ℘'[L] z / a^3 := by
  unfold derivWeierstrassP
  rw [← s.equiv.tsum_eq, neg_div, ← tsum_div_const]
  refine congrArg Neg.neg (tsum_congr fun w => ?_)
  rw [s.equiv_coe, ← mul_sub, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

lemma G (s : LatticeScale L M a) (n : ℕ) : M.G n = L.G n / a^n := by
  unfold PeriodPair.G
  rw [← s.equiv.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [s.equiv_coe, mul_pow, mul_inv_rev, div_eq_mul_inv]

lemma g₂ (s : LatticeScale L M a) : M.g₂ = L.g₂ / a^4 := by
  rw [PeriodPair.g₂, s.G, PeriodPair.g₂, mul_div_assoc]

lemma g₃ (s : LatticeScale L M a) : M.g₃ = L.g₃ / a^6 := by
  rw [PeriodPair.g₃, s.G, PeriodPair.g₃, mul_div_assoc]

lemma of_coeffs (ha : a ≠ 0) (h₂ : M.g₂ = L.g₂ / a^4) (h₃ : M.g₃ = L.g₃ / a^6) :
    LatticeScale L M a := by
  have s := scalePair_scale L a ha
  simpa using s.trans (of_eq (lattice_ext (s.g₂.trans h₂.symm) (s.g₃.trans h₃.symm)))

end LatticeScale

/-! ### Discriminant and invariant -/

variable {K : Type*} [Field K]

/-- Discriminant in (g₂,g₃) coordinates. -/
def disc (p q : K) : K := p^3 - 27*q^2

def invariant (p q : K) : K := 1728 * p^3 / disc p q

def pairJ (L : PeriodPair) : ℂ := invariant L.g₂ L.g₃

variable {p q r s : K}

lemma disc_scale (t : K) : disc (p / t^4) (q / t^6) = disc p q / t^12 := by
  unfold disc; ring

lemma invariant_scale {t : K} (ht : t ≠ 0) :
    invariant (p / t^4) (q / t^6) = invariant p q := by
  rw [invariant, disc_scale, invariant, div_pow, ← pow_mul, ← mul_div_assoc]
  exact div_div_div_cancel_right₀ (pow_ne_zero 12 ht) _ _

variable [CharZero K]

lemma nonsingular (h : disc p q ≠ 0) {u : K} (hu : 4*u^3 - p*u - q = 0) :
    6*u^2 - p / 2 ≠ 0 := by
  intro e
  have hp : p = 12*u^2 := by linear_combination -2*e
  rw [hp] at h hu
  have hq : q = -8*u^3 := by linear_combination -hu
  exact h (by rw [hq, disc]; ring)

lemma singular (h : disc p q = 0) :
    ∃ u : K, 4*u^3 - p*u - q = 0 ∧ 6*u^2 - p / 2 = 0 := by
  unfold disc at h
  by_cases hp : p = 0
  · simp [hp] at h
    exact ⟨0, by simp [h], by simp [hp]⟩
  let u := -(3*q)/(2*p)
  have hu : (2*p)*u = -(3*q) := by unfold u; field_simp
  have e : 6*u^2 - p / 2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    linear_combination 3/2 * (2*p*u - 3*q) * hu - h/2
  refine ⟨u, ?_, e⟩
  linear_combination (2*u/3)*e - hu/3

lemma disc_ne (L : PeriodPair) : disc L.g₂ L.g₃ ≠ 0 := by
  intro h
  obtain ⟨u, hu,e⟩ := singular h
  obtain ⟨z,hz,rfl,d⟩ := cubic_surj L (x := u) (y := 0) (by rw [hu]; norm_num)
  have he : ℘[L] =ᶠ[𝓝 z] fun _ => ℘[L] z := by
    rw [eventuallyEq_iff_sub]
    refine linear_ode ((ana_X hz).sub analyticAt_const) (ana_Y hz)
      (((ana_X hz).add (analyticAt_const (v := ℘[L] z))).mul
        (analyticAt_const (v := (6 : ℂ)))) (sub_self _) d ?_
    filter_upwards [off_lat hz] with t ht
    refine ⟨(deriv_X ht).sub_const _, ?_⟩
    convert! deriv_Y ht using 1
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    linear_combination -e
  exact pole_X L.lattice.zero_mem ⟨_, analyticAt_const,
    meromorphic_id L.meromorphic_weierstrassP (fun _ => analyticAt_const.meromorphicAt)
      (he.filter_mono nhdsWithin_le_nhds) 0⟩

lemma invariant_zero (h : disc p q ≠ 0) : invariant p q = 0 ↔ p = 0 := by
  simp [invariant, h]

lemma invariant_special (h : disc p q ≠ 0) : invariant p q = 1728 ↔ q = 0 := by
  rw [invariant, div_eq_iff h, mul_right_inj' (by norm_num : (1728:K) ≠ 0)]
  simp [disc, sub_eq_add_neg]

lemma inv_inj_right (hp : p ≠ 0) (h : invariant p q = invariant p s) : q^2 = s^2 := by
  have hd : disc p q = disc p s := by
    rw [invariant, invariant, div_eq_mul_inv, div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hp)) h)
  rw [disc, disc] at hd
  linear_combination -hd/27

variable [IsAlgClosed K]

lemma invariant_surj (c : K) : ∃ p q, disc p q ≠ 0 ∧ invariant p q = c := by
  obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq (c / 1728) (by decide : 0 < 3)
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq ((p^3-1) / 27) (by decide : 0 < 2)
  have h : disc p q = 1 := by rw [disc,hq]; ring
  exact ⟨p,q,by rw [h]; simp,by rw [invariant,h,hp]; ring⟩

lemma scale_of_invariant (hpq : disc p q ≠ 0) (hrs : disc r s ≠ 0)
    (h : invariant p q = invariant r s) :
    ∃ t : K, t ≠ 0 ∧ r = p / t^4 ∧ s = q / t^6 := by
  have step {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ} (hn : 0 < n) :
      ∃ t, t ≠ 0 ∧ y = x / t^n := by
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (x / y) hn
    refine ⟨t,fun e => div_ne_zero hx hy ?_, ?_⟩
    · rw [← ht, e, zero_pow hn.ne']
    · rw [ht]; field_simp
  have iff : p = 0 ↔ r = 0 := by rw [← invariant_zero hpq, h, invariant_zero hrs]
  by_cases hp : p = 0
  · subst p
    obtain rfl := iff.mp rfl
    simp [disc] at hpq hrs
    obtain ⟨t,ht,e⟩ := step hpq hrs (by decide : 0 < 6)
    exact ⟨t,ht,by simp,e⟩
  have hr := iff.not.mp hp
  obtain ⟨t,ht,rfl⟩ := step hp hr (by decide : 0 < 4)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (inv_inj_right hr
    (h.symm.trans (invariant_scale ht).symm)) with e | e
  · exact ⟨t,ht,rfl,e⟩
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  have i4 : i^4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, hi]; ring
  have i6 : i^6 = -1 := by rw [show 6 = 4+2 from rfl, pow_add, i4, hi, one_mul]
  exact ⟨t*i, mul_ne_zero ht (by rintro rfl; simp at i4),
    by rw [mul_pow, i4, mul_one], by rw [mul_pow, i6, mul_neg_one, div_neg, ← e]⟩

lemma LatticeScale.pairJ_eq (s : LatticeScale L M a) : pairJ M = pairJ L := by
  rw [pairJ, s.g₂, s.g₃, invariant_scale s.ne, pairJ]

lemma pairJ_eq : pairJ L = pairJ M ↔ ∃ a, LatticeScale L M a := by
  refine ⟨fun e => ?_, fun ⟨_,s⟩ => s.pairJ_eq.symm⟩
  obtain ⟨a,ha,hp,hq⟩ := scale_of_invariant (disc_ne L) (disc_ne M) e
  exact ⟨a,.of_coeffs ha hp hq⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
