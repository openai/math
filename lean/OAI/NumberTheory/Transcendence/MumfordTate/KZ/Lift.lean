module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.RootAux
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.SAMeasure
public import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier

/-!
# From polynomial preparation to semialgebraic preparation, in any dimension

The result `finite_poly_test` says that to prepare finitely many SA functions,
it suffices (up to final ramification) to prepare finitely many polynomials.
We use no degree or complexity bounds. Internally we work at an ultrafilter
of charts, already preparing all polynomials and their radicals. Values of
an SA function then come under control via an induction on the degree of a
polynomial equation for it. A secure-root argument lifts an implicitly
regular center (inductively prepared using derivatives) to the desired root.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

open Polynomial Geo

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

variable {n : ℕ}

/-- Evaluation. -/
def pv (p : Poly n) (x : BoxSpace n) : ℝ := MvPolynomial.aeval x p

/-- Univariate specialization. -/
def sp (p : Polynomial (Poly n)) (x : BoxSpace n) : ℝ[X] :=
  p.map (MvPolynomial.aeval x).toRingHom

@[sadef] lemma sa_pv (p : Poly n) : SA ∅ (pv p) :=
  SA.mv_aeval _ SA.self fun _ => SA.ratCast _

section
variable (p : Polynomial (Poly n)) (x : BoxSpace n)

lemma coeff_sp (i) : (sp p x).coeff i = pv (p.coeff i) x := coeff_map ..

lemma deriv_sp : derivative (sp p x) = sp (derivative p) x := derivative_map ..

lemma hasse_sp (i : ℕ) : hasseDeriv i (sp p x) = sp (hasseDeriv i p) x := by
  ext
  simp [sp, hasseDeriv_coeff]

lemma degree_sp : (sp p x).natDegree ≤ p.natDegree := natDegree_map_le

@[sadef 1500] lemma sa_eval_sp : SA ∅ (fun t : BoxSpace n × ℝ => (sp p t.1).eval t.2) := by
  simp only [sp, eval_map]
  exact SA.eval₂ p SA.self.snd fun d => (sa_pv _).comp SA.self.fst

@[sadef 1500] lemma sa_mark : SA ∅ (fun t : BoxSpace n × ℝ => Mark (sp p t.1) t.2) := by
  have he (q : ℝ[X]) : q = 0 ↔ ∀ y, q.eval y = 0 :=
    ⟨by rintro rfl; simp, fun h => Polynomial.funext (by simpa using h)⟩
  simp only [Mark, ne_eq, he]
  sadef

@[sadef 1500] lemma sa_center :
    SA ∅ (fun t : BoxSpace n × ℝ => center (sp p t.1) t.2) := by
  refine SA.of_iff (fun t => Center (sp p t.1) t.2) ?_ (fun _ _ => center_eq)
  simp only [Center, Critical, deriv_sp]
  sadef
end

@[sadef] lemma sa_rad (k : ℕ) : SA ∅ (rad k) := by
  by_cases hk : k = 0
  · subst k; unfold rad; simp; sadef
  refine SA.of_unique (p := fun x y => 0 ≤ y ∧ y ^ k = |x|) (by sadef)
    (fun x => ⟨rad_nonneg _ _, rad_pow hk _⟩) ?_
  intro x y h
  rw [rad, ← h.2, Real.pow_rpow_inv_natCast h.1 hk]

lemma sp_cons (p : Poly (n+1)) (y : ℝ) (x : BoxSpace n) :
    (sp (MvPolynomial.finSuccEquiv ℚ n p) x).eval y = pv p (Fin.cons y x) := by
  rw [sp, eval_map]
  exact SA.eval₂_finSuccEquiv p y x

lemma sp_law [SA.QE] {f : BoxSpace n → ℝ} (hf : SA ∅ f) :
    ∃ p : Polynomial (Poly n), p ≠ 0 ∧ ∀ x, (sp p x).eval (f x) = 0 := by
  obtain ⟨p, hp, he⟩ := SA.QF.has_polynomial_law (e := algebraMap ℚ ℝ) f
    (SA.qf_empty (by sadef) _)
  refine ⟨p, hp, fun x => ?_⟩
  rw [sp, eval_map]
  exact he x

abbrev MapBox (n : ℕ) := BoxSpace n → BoxSpace n

structure Fine (n : ℕ) where
  U : Ultrafilter (MapBox n)
  open_image : ∀ᶠ τ in U.toFilter, IsOpen (τ '' box)
  poly (p : Poly n) : ∀ᶠ τ in U.toFilter, Ready (pv p ∘ τ)
  radical (k : ℕ) (p : Poly n) : ∀ᶠ τ in U.toFilter, Ready (rad k ∘ pv p ∘ τ)

namespace Fine
variable (u : Fine n)

/-- The filter of unions of images of charts in the ultrafilter.
This filter is prime on semialgebraic predicates, since these are
eventually stable on whole charts. -/
def μ : Filter (BoxSpace n) := u.U.toFilter.bind fun τ => (𝓟 box).map τ

variable {u} {p q : BoxSpace n → Prop}

lemma μ_iff : (∀ᶠ x in u.μ, p x) ↔ ∀ᶠ τ in u.U.toFilter, ∀ x ∈ box, p (τ x) := by
  simp only [μ, eventually_bind, eventually_map, eventually_principal]

instance : NeBot u.μ := by
  rw [← frequently_true_iff_neBot]
  intro h
  obtain ⟨τ, hτ⟩ := (μ_iff.mp h).exists
  exact hτ _ half_box trivial

open MeasureTheory in
lemma ev_pv {p : Poly n} (hp : p ≠ 0) : ∀ᶠ x in u.μ, pv p x ≠ 0 := by
  rw [μ_iff]
  filter_upwards [u.open_image, u.poly p] with τ ho h
  refine h.ne_or_zero.resolve_right (fun hz => ?_)
  have hd : Dense {x | pv p x ≠ 0} :=
    Measure.dense_of_ae (SA.ae_eval₂_ne_zero (algebraMap ℚ ℝ).injective hp)
  obtain ⟨_, ⟨x, hx, rfl⟩, hn⟩ := hd.inter_open_nonempty _ ho (ne_box.image τ)
  exact hn (hz x hx)

lemma ev_sp {p : Polynomial (Poly n)} (hp : p ≠ 0) : ∀ᶠ x in u.μ, sp p x ≠ 0 := by
  filter_upwards [ev_pv (u := u) (leadingCoeff_ne_zero.mpr hp)] with x hx he
  apply hx
  rw [leadingCoeff, ← coeff_sp, he, coeff_zero]

lemma dichotomy [SA.QE] (u : Fine n) (hp : SA ∅ p) :
    (∀ᶠ x in u.μ, p x) ∨ ∀ᶠ x in u.μ, ¬ p x := by
  have h := hp.qf_empty (algebraMap ℚ ℝ)
  clear hp
  induction h with
  | pos f =>
    rw [μ_iff, μ_iff, ← Ultrafilter.eventually_or]
    filter_upwards [u.poly f] with τ hτ
    rcases hτ.sign with h|h|h
    · exact .inl h
    · exact .inr fun x hx => (h x hx).not_gt
    · exact .inr fun x hx => (h x hx).not_gt
  | and _ _ ih ij =>
    rcases ih with ih|ih
    · exact ij.imp ih.and fun h => h.mono fun _ hn h => hn h.2
    · exact .inr (ih.mono fun _ hn h => hn h.1)
  | not _ ih => simpa only [not_not] using ih.symm

lemma cases_or [SA.QE] (hp : SA ∅ p) (h : ∀ᶠ x in u.μ, p x ∨ q x) :
    (∀ᶠ x in u.μ, p x) ∨ ∀ᶠ x in u.μ, q x :=
  (u.dichotomy hp).imp_right fun hn => (h.and hn).mono fun _ hx => hx.1.resolve_left hx.2

lemma cases_finite [SA.QE] {ι : Type*} [Finite ι] {p : ι → BoxSpace n → Prop}
    (hp : ∀ i, SA ∅ (p i)) (h : ∀ᶠ x in u.μ, ∃ i, p i x) :
    ∃ i, ∀ᶠ x in u.μ, p i x := by
  by_contra hn
  have hn' := eventually_all.mpr fun i =>
    (u.dichotomy (hp i)).resolve_left (fun he => hn ⟨i, he⟩)
  obtain ⟨x, ⟨i, hi⟩, hx⟩ := (h.and hn').exists
  exact hx i hi

variable {f g : BoxSpace n → ℝ}

lemma ev_abs [SA.QE] (u : Fine n) (hf : SA ∅ f) (hg : SA ∅ g) :
    (∀ᶠ x in u.μ, |f x| ≤ |g x|) ∨ ∀ᶠ x in u.μ, |g x| ≤ |f x| :=
  cases_or (by sadef) (Eventually.of_forall fun _ => le_total ..)

lemma ev_compare [SA.QE] (u : Fine n) (hf : SA ∅ f) (hg : SA ∅ g) :
    ∀ᶠ τ in u.U.toFilter, Compare (f ∘ τ) (g ∘ τ) := by
  rcases u.ev_abs hf hg with h|h
  · exact (μ_iff.mp h).mono fun _ h => .inl (box_O.mpr ⟨1, by simpa using h⟩)
  · exact (μ_iff.mp h).mono fun _ h => .inr (box_O.mpr ⟨1, by simpa using h⟩)

def Prep (u : Fine n) (f : BoxSpace n → ℝ) : Prop :=
  ∀ᶠ τ in u.U.toFilter, Ready (f ∘ τ)

namespace Prep

lemma congr (hf : u.Prep f) (he : f =ᶠ[u.μ] g) : u.Prep g := by
  filter_upwards [hf, μ_iff.mp he] with τ h he
  exact h.congr (fun x hx => he x hx)

lemma mul (hf : u.Prep f) (hg : u.Prep g) : u.Prep (fun x => f x * g x) := by
  filter_upwards [hf, hg] with τ h h'
  exact h.mul h'

lemma div (hf : u.Prep f) (hg : u.Prep g) : u.Prep (fun x => f x / g x) := by
  filter_upwards [hf, hg] with τ h h'
  exact h.div h'

lemma neg (hf : u.Prep f) : u.Prep (fun x => -f x) := by
  filter_upwards [hf] with τ h
  exact h.neg

lemma pow (hf : u.Prep f) (k : ℕ) : u.Prep (fun x => f x ^ k) := by
  filter_upwards [hf] with τ h
  exact h.pow k

lemma add [SA.QE] (hf : u.Prep f) (hg : u.Prep g) (sf : SA ∅ f) (sg : SA ∅ g)
    {C : ℝ} (h : ∀ᶠ x in u.μ, max |f x| |g x| ≤ C * |f x + g x|) :
    u.Prep (fun x => f x + g x) := by
  rcases u.ev_abs sg sf with he|he
  · filter_upwards [hf, hg, μ_iff.mp he, μ_iff.mp h] with τ hf hg he h
    exact hf.add hg he fun x hx => le_trans (le_max_left ..) (h x hx)
  · simp_rw [add_comm (f _)] at h ⊢
    filter_upwards [hf, hg, μ_iff.mp he, μ_iff.mp h] with τ hf hg he h
    exact hg.add hf he fun x hx => le_trans (le_max_right ..) (h x hx)
end Prep

variable [SA.QE]

/-- Preparation up to bounded factors, via balancing two terms. -/
lemma coarse (sf : SA ∅ f) (hn : ∀ᶠ x in u.μ, f x ≠ 0) :
    ∃ b, SA ∅ b ∧ u.Prep b ∧ ∃ c C : ℝ, 0 < c ∧
      ∀ᶠ x in u.μ, f x / b x ∈ Icc c C := by
  obtain ⟨p, hp, he⟩ := sp_law sf
  let d := p.natDegree
  let D : ℝ := (d:ℝ)+1
  let B (i j : Fin (d+1)) (x : BoxSpace n) :=
    rad (j.val-i.val) (pv (p.coeff i) x) / rad (j.val-i.val) (pv (p.coeff j) x)
  have H : ∃ a : Fin (d+1) × Fin (d+1), ∀ᶠ x in u.μ, |f x| / B a.1 a.2 x ∈ Icc D⁻¹ D := by
    apply cases_finite
    · simp only [mem_Icc, D, B]
      sadef
    filter_upwards [hn, ev_sp hp] with x hx hn
    obtain ⟨i, j, _, h⟩ := root_scale hn (degree_sp _ _) hx (he x)
    rw [coeff_sp, coeff_sp] at h
    exact ⟨(i, j), h⟩
  obtain ⟨⟨i, j⟩, h⟩ := H
  have sb : SA ∅ (B i j) := by unfold B; sadef
  have hb : u.Prep (B i j) := Prep.div (u.radical _ _) (u.radical _ _)
  rcases u.dichotomy (p := fun x => 0 ≤ f x) (by sadef) with hs|hs
  · refine ⟨_, sb, hb, D⁻¹, D, by unfold D; positivity, ?_⟩
    filter_upwards [h, hs] with x hx hs
    rwa [abs_of_nonneg hs] at hx
  · refine ⟨_, sb.neg, hb.neg, D⁻¹, D, by unfold D; positivity, ?_⟩
    filter_upwards [h, hs] with x hx hs
    rwa [abs_of_neg (not_le.mp hs), neg_div, ← div_neg] at hx

lemma prep_secure {P : BoxSpace n → ℝ[X]} {d : ℕ}
    (hd : ∀ x, (P x).natDegree ≤ d)
    (sa : ∀ i, SA ∅ (fun x => (P x).coeff i))
    (hp : ∀ i, u.Prep (fun x => (P x).coeff i))
    {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ x in u.μ, P x ≠ 0 ∧ f x ∈ Icc c C ∧ Secure (P x) (f x)) :
    u.Prep f := by
  filter_upwards [
    eventually_all.mpr (fun i : Fin (d+1) => hp i),
    eventually_all.mpr (fun i : Fin (d+1) =>
      eventually_all.mpr (fun j : Fin (d+1) => u.ev_compare (sa i) (sa j))),
    μ_iff.mp h] with τ hr hm h
  have clear : Clear d (P ∘ τ) := ⟨fun _ _ => hd _, hr, hm⟩
  exact clear.root (fun he => (h _ half_box).1 (he _ half_box)) hc fun x hx => (h x hx).2

variable {p : Polynomial (Poly n)}

lemma prep_with_center (sf : SA ∅ f) (hp : p ≠ 0)
    (hz : ∀ᶠ x in u.μ, (sp p x).eval (f x) = 0)
    (sg : SA ∅ g) (hg : ∀ x, Center (sp p x) (f x) (g x))
    (ih : ∀ q, u.Prep (fun x => (sp q x).eval (g x))) :
    u.Prep f := by
  have hgc : u.Prep g := by simpa [sp] using ih X
  rcases u.dichotomy (p := fun x => f x - g x = 0) (by sadef) with he|hne
  · exact hgc.congr (he.mono fun _ e => (sub_eq_zero.mp e).symm)
  obtain ⟨b, sb, hb, c, C, hc, h⟩ := coarse (sf.sub sg) hne
  have hn : ∀ᶠ x in u.μ, b x ≠ 0 := by
    filter_upwards [h] with x hx e
    exact (hc.trans_le hx.1).ne (by simp [e])
  have hw : u.Prep (fun x => (f x - g x) / b x) := by
    apply prep_secure (P := fun x => shift (sp p x) (g x) (b x)) (d := p.natDegree)
      (C := C) _ _ _ hc
    · filter_upwards [h, hn, hz, ev_sp hp] with x hx hn hz hne
      exact ⟨shift_ne hne hn, hx, (hg x).secure hz (hc.trans_le hx.1)⟩
    · exact fun x => (shift_degree ..).trans (degree_sp p x)
    · simp only [shift_coeff, hasse_sp]
      sadef
    · simp only [shift_coeff, hasse_sp]
      exact fun i => (ih _).mul (hb.pow i)
  have hw' : u.Prep (fun x => f x - g x) :=
    (hw.mul hb).congr (hn.mono fun _ hn => div_mul_cancel₀ _ hn)
  rw [show f = fun x => g x + (f x - g x) from funext fun _ => by ring]
  refine hgc.add hw' sg (sf.sub sg) (C := 2) (Eventually.of_forall fun x => ?_)
  have h := (hg x).bound
  rw [add_sub_cancel]
  have := abs_sub (f x) (f x - g x)
  rw [sub_sub_cancel] at this
  exact max_le (by linarith) (by linarith [abs_nonneg (f x)])

lemma prep_root (sf : SA ∅ f) (hp : p ≠ 0)
    (hz : ∀ᶠ x in u.μ, (sp p x).eval (f x) = 0) :
    u.Prep f := by
  induction d : p.natDegree using Nat.strong_induction_on generalizing p f with
  | h d₀ ih =>
  let g (x : BoxSpace n) := center (sp p x) (f x)
  have sg : SA ∅ g := by sadef
  have hg : ∀ x, Center (sp p x) (f x) (g x) := fun _ => center_spec ..
  apply prep_with_center sf hp hz sg hg
  intro q
  have hcrit : ∀ᶠ x in u.μ, Critical (sp p x) (g x) :=
    Eventually.of_forall fun x => (hg x).1
  simp only [Critical, deriv_sp] at hcrit
  rcases cases_or (by sadef) hcrit with he|he
  · refine Prep.congr (u.poly (q.eval 0)) ?_
    filter_upwards [he] with x hx
    rw [hx, sp, eval_zero_map]
    rfl
  obtain ⟨r, hr, hz⟩ :
      ∃ r : Polynomial (Poly n), r.natDegree ≤ p.natDegree ∧
        ∀ᶠ x in u.μ, Mark (sp (derivative r) x) (g x) := by
    rcases cases_or (by sadef) he with he|he
    · exact ⟨_, le_rfl, he⟩
    · exact ⟨_, (natDegree_derivative_le p).trans (Nat.sub_le ..), he⟩
  have hn : derivative r ≠ 0 := by
    intro e
    obtain ⟨x, hx⟩ := hz.exists
    exact hx.1 (by simp [sp, e])
  obtain ⟨a, ha, hda, b, hab⟩ := dvd_comp_small hn q
  have hn' : r.natDegree ≠ 0 := by
    intro e; apply hn; rw [eq_C_of_natDegree_eq_zero e, derivative_C]
  have hd : a.natDegree < d₀ :=
    lt_of_le_of_lt hda ((natDegree_derivative_lt hn').trans_le (hr.trans_eq d))
  refine ih _ hd (by sadef) ha ?_ rfl
  filter_upwards [hz] with x hx
  rw [← eval_comp]
  unfold sp
  rw [← Polynomial.map_comp, hab, Polynomial.map_mul, eval_mul]
  exact mul_eq_zero_of_left hx.2 _

lemma prep (u : Fine n) (sf : SA ∅ f) : u.Prep f := by
  obtain ⟨p, hp, hz⟩ := sp_law sf
  exact prep_root sf hp (Eventually.of_forall hz)

end Fine

lemma ram_image {k} (hk : k ≠ 0) : ram k '' (@box n) = box := by
  refine (image_subset_iff.mpr (ram_box hk)).antisymm (fun y hy => ?_)
  refine ⟨fun i => rad k (y i), mem_box.mpr (fun i => ⟨rad_pos k (box_pos hy i).ne', ?_⟩), ?_⟩
  · have h : rad k (y i) ^ k < 1 ^ k := by
      rw [rad_pow hk, abs_of_pos (box_pos hy i), one_pow]
      exact (mem_box.mp hy i).2
    exact lt_of_pow_lt_pow_left₀ _ zero_le_one h
  · ext i
    exact (rad_pow hk _).trans (abs_of_pos (box_pos hy i))

/-- Finite generation of readiness, up to a common ramification. -/
theorem finite_poly_test [SA.QE] {ι : Type*} [Finite ι] {f : ι → BoxSpace n → ℝ}
    (sf : ∀ i, SA ∅ (f i)) :
    ∃ (s : Finset (Poly n)) (N : ℕ), N ≠ 0 ∧
      ∀ τ : MapBox n, IsOpen (τ '' box) → (∀ p ∈ s, Ready (pv p ∘ τ)) →
        ∀ i, Ready (f i ∘ τ ∘ ram N) := by
  classical
  by_contra! h
  let A := Finset (Poly n) × ℕ
  have hn (a : A) : a.2.factorial ≠ 0 := Nat.factorial_ne_zero _
  choose τ ho hp bad using fun a : A => h a.1 _ (hn a)
  let σ (a : A) := τ a ∘ ram a.2.factorial
  let U := (Ultrafilter.of atTop).map σ
  have he {P : MapBox n → Prop} (hP : ∀ᶠ a in atTop, P (σ a)) : ∀ᶠ τ in U.toFilter, P τ :=
    eventually_map.mpr (hP.filter_mono (Ultrafilter.of_le _))
  have ev (p) (k) : ∀ᶠ a : A in atTop, Ready (pv p ∘ τ a) ∧ k ≤ a.2 :=
    (eventually_ge_atTop (α := A) ({p}, k)).mono fun a ha =>
      ⟨hp a p (ha.1 (Finset.mem_singleton_self _)), ha.2⟩
  let u : Fine n :=
    { U := U
      open_image := by
        refine he (.of_forall fun a => ?_)
        unfold σ
        rw [image_comp, ram_image (hn a)]
        exact ho a
      poly := fun p => he ((ev p 0).mono fun a ha =>
        ha.1.comp (ram_ready _) (ram_box (hn a)))
      radical := by
        intro k p
        refine he ((ev p k).mono fun a ha => ?_)
        by_cases hk : k = 0
        · simpa [hk, Function.comp_def, rad] using Ready.one (n := n)
        exact ha.1.ram_rad (Nat.dvd_factorial (Nat.pos_of_ne_zero hk) ha.2) (hn a) }
  have hgood : ∀ᶠ τ in U.toFilter, ∀ i, Ready (f i ∘ τ) :=
    eventually_all.mpr fun i => u.prep (sf i)
  have hbad : ∀ᶠ τ in U.toFilter, ∃ i, ¬ Ready (f i ∘ τ) :=
    he (.of_forall bad)
  obtain ⟨_, hg, i, hi⟩ := (hgood.and hbad).exists
  exact hi (hg i)

end OAI.NumberTheory.Transcendence.Rect
