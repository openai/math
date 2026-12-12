module

public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Fixed
public import OAI.NumberTheory.Transcendence.Shared.PowBound
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots

/-!
# Diophantine transfer with growth

`Pace` keeps track of quantities singly-exponential in a power of a scale.
The growing-degree and hybrid bounds majorize negative logs of nonzero evaluations
at that pace (optionally times one plus height), for corresponding size bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Dioph

open Real

lemma self_le_two_pow {x : ℝ} (hx : 0 ≤ x) : x ≤ (2 : ℝ)^x :=
  (le_trans (by linarith) (two_mul_le_exp (x := x/2))).trans
    (le_two_pow (by positivity) (by linarith))

abbrev Poly (f : ℝ → ℝ) := PowBound f (fun x ↦ x)

lemma clamp_pow {f : ℝ → ℝ} (hf : Poly f) (c : ℝ) : Poly (fun x ↦ max 1 (f x) ^ c) :=
  (((PowBound.const 1).max hf).pow ⌈c⌉₊).of_le (fun _ ↦ rpow_nonneg (by positivity) _)
    (fun _ ↦ (rpow_le_rpow_of_exponent_le (le_max_left ..) (Nat.le_ceil c)).trans_eq
      (rpow_natCast ..))

def Pace (f : ℝ → ℝ) : Prop :=
  ∃ u, Poly u ∧ ∀ x, |f x| ≤ (2 : ℝ)^(u x)

def boost (c x : ℝ) : ℝ := (2 : ℝ)^(max 1 x ^ c)

lemma boost_ge (c x : ℝ) : 1 ≤ boost c x :=
  one_le_rpow one_le_two (rpow_nonneg (by positivity) _)


namespace Pace

variable {f g : ℝ → ℝ}

lemma poly (hf : Poly f) : Pace f :=
  ⟨_, hf.abs, fun _ ↦ self_le_two_pow (abs_nonneg _)⟩

lemma const (c : ℝ) : Pace (fun _ ↦ c) := poly (PowBound.const c)

lemma pow_two (hf : Poly f) : Pace (fun x ↦ (2 : ℝ)^(f x)) :=
  ⟨_, hf, fun _ ↦ (abs_of_nonneg (by positivity)).le⟩

lemma boosted (c : ℝ) (hf : Poly f) : Pace (fun x ↦ boost c (f x)) :=
  pow_two (clamp_pow hf c)

lemma arg : Pace (fun x ↦ x) := poly PowBound.arg

lemma add (hf : Pace f) (hg : Pace g) : Pace (fun x ↦ f x + g x) := by
  obtain ⟨u, hu, bu⟩ := hf
  obtain ⟨v, hv, bv⟩ := hg
  refine ⟨_, (PowBound.const 1).add (hu.max hv), fun x ↦ (abs_add_le ..).trans ?_⟩
  rw [rpow_add zero_lt_two, rpow_one, two_mul]
  exact add_le_add
    ((bu x).trans (rpow_le_rpow_of_exponent_le one_le_two (le_max_left ..)))
    ((bv x).trans (rpow_le_rpow_of_exponent_le one_le_two (le_max_right ..)))

lemma mul (hf : Pace f) (hg : Pace g) : Pace (fun x ↦ f x * g x) := by
  obtain ⟨u, hu, bu⟩ := hf
  obtain ⟨v, hv, bv⟩ := hg
  refine ⟨_, hu.add hv, fun x ↦ ?_⟩
  rw [abs_mul, rpow_add zero_lt_two]
  exact mul_le_mul (bu x) (bv x) (abs_nonneg _) (by positivity)

lemma bound (hf : Pace f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x → f x ≤ (2 : ℝ)^(x^c) := by
  obtain ⟨u, hu, bu⟩ := hf
  obtain ⟨n, hn, h⟩ := ((Filter.eventually_gt_atTop 0).and hu.bound).exists
  exact ⟨n, by positivity, fun x hx ↦ (le_abs_self _).trans ((bu x).trans
    (rpow_le_rpow_of_exponent_le one_le_two ((h x hx).trans_eq (rpow_natCast ..).symm)))⟩

lemma qua (hf : Pace f) :
    ∃ c : ℝ, 2 ≤ c ∧ ∀ x : ℝ, 1 ≤ x → f x ≤ (2 : ℝ)^(c * x^c) := by
  obtain ⟨_, ⟨n, hn⟩, bu⟩ := hf
  let c := max 2 (max ((2 : ℝ)^n) (n : ℝ))
  refine ⟨c, le_max_left .., fun x hx ↦ (le_abs_self _).trans ((bu x).trans
    (rpow_le_rpow_of_exponent_le one_le_two ((le_abs_self _).trans ((hn x).trans ?_))))⟩
  rw [abs_of_pos (by positivity : 0 < x)]
  calc
    _ ≤ (2 * x)^n := pow_le_pow_left₀ (by positivity) (max_le (by linarith) (by linarith)) _
    _ ≤ c * x^c := by
      have hc : 2 ≤ c := le_max_left ..
      rw [mul_pow, ← rpow_natCast x]
      exact mul_le_mul (le_max_of_le_right (le_max_left ..))
        (rpow_le_rpow_of_exponent_le hx (le_max_of_le_right (le_max_right ..))) (by positivity)
        (by positivity)

end Pace

variable {ι κ : Type*} [Finite ι] {x : ι → ℂ}
open MvPolynomial

/-! ## Growing degrees -/

private lemma growing_biInt (hx : HasGrowingMeasure x) {D : ℝ → ℝ} (hD : Poly D) :
    ∃ b : ℝ → ℝ, Pace b ∧ ∀ J, 1 ≤ D J →
      1 ≤ b J ∧ BiInt x (D J) (D J) (b J) := by
  obtain ⟨A, hA, hu⟩ := norm_aeval_int_le x
  obtain ⟨c, hc⟩ := hx
  let b := fun J ↦ boost c (2 * D J) + (A * D J + D J)
  refine ⟨b, (Pace.boosted c ((PowBound.const 2).mul hD)).add
    (Pace.poly (((PowBound.const A).mul hD).add hD)), ?_⟩
  intro J hd
  have hl : boost c (2 * D J) ≤ b J := le_add_of_nonneg_right (by positivity)
  have hr : A * D J + D J ≤ b J := le_add_of_nonneg_left (zero_le_one.trans (boost_ge ..))
  refine ⟨(boost_ge ..).trans hl, ?_⟩
  intro f hf hne
  rw [log_bounds hne]
  refine ⟨?_, (hu hf.deg hf.coeff).trans (exp_le_exp.mpr hr)⟩
  refine (exp_le_exp.mpr (neg_le_neg hl)).trans
    ((le_two_pow_neg _ (zero_le_one.trans (boost_ge ..))).trans ?_)
  rw [boost, max_eq_right (by linarith : 1 ≤ 2 * D J)]
  exact hc (2 * D J) (by linarith) f (hf.deg.trans (by linarith))
    (fun i ↦ (hf.coeff i).trans (le_two_pow (by positivity) le_rfl)) hne

lemma growing_bi (hx : HasGrowingMeasure x) {D : ℝ → ℝ} (hD : Poly D) :
    ∃ b : ℝ → ℝ, Pace b ∧ ∀ J, 1 ≤ b J ∧ Bi x (D J) (D J) (D J) (b J) := by
  let E := fun J ↦ max (D J) (Nat.card ι + (2 : ℝ))
  have hE : Poly E := hD.max (PowBound.const _)
  obtain ⟨b, pb, hb⟩ := growing_biInt hx ((hE.pow 6).mul hE)
  refine ⟨_, (Pace.const 3).mul pb, fun J ↦ ?_⟩
  have ed : Nat.card ι + (2 : ℝ) ≤ E J := le_max_right ..
  have e1 : 1 ≤ E J := one_le_two.trans
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans ed)
  obtain ⟨b1, bi⟩ := hb J (one_le_mul_of_one_le_of_one_le (one_le_pow₀ e1) e1)
  have d : D J ≤ E J := le_max_left ..
  refine ⟨one_le_mul_of_one_le_of_one_le (by norm_num) b1, (Bi.of_int ed e1 b1 ?_).mono
    d d d le_rfl⟩
  exact fun {_} hf ↦ bi (hf.mono (le_mul_of_one_le_right (by positivity) e1) le_rfl)

lemma growing_paths (hx : HasGrowingMeasure x) {D : ℝ → ℝ} (hD : Poly D) (s : ℕ) :
    ∃ b : ℝ → ℝ, Pace b ∧ ∀ J, 1 ≤ b J ∧ ∀ y : Fin s → ℂ, Paths x y (D J) (D J) (D J) →
      Bi (Sum.elim x y) (D J) (D J) (D J) (b J) := by
  let E := fun J ↦ max (D J) ((Nat.card ι : ℝ) + s + 2)
  have hE : Poly E := hD.max (PowBound.const _)
  obtain ⟨b, pb, hb⟩ := growing_bi hx ((hE.pow (12^s)).mul hE)
  refine ⟨_, (Pace.const (3^s)).mul pb, fun J ↦ ?_⟩
  obtain ⟨b1, bi⟩ := hb J
  have ed : (Nat.card ι : ℝ) + s + 2 ≤ E J := le_max_right ..
  have e1 : 1 ≤ E J := one_le_two.trans
    ((le_add_of_nonneg_left (by positivity)).trans ed)
  have d : D J ≤ E J := le_max_left ..
  have d' := le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans e1) (12^s)) e1
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) b1, fun y hy ↦
    (Bi.paths ?_ ed e1 e1 b1 (bi.mono d' d' le_rfl le_rfl)).mono d d d le_rfl⟩
  intro i
  obtain ⟨A, hA, ha⟩ := hy i
  exact ⟨A, hA.mono d d d, ha⟩

omit [Finite ι] in
private lemma size_growing {B : ℝ} {f : MvPolynomial ι qbar} (h : HasBranchSize B f) :
    MvSize B B B f :=
  ⟨h.1, h.2.1, (le_div_self (affineHeight_nonneg _) log2_pos log2_le).trans h.2.2⟩

lemma growing_branch (hx : HasGrowingMeasure x) : HasGrowingBranchMeasure x := by
  intro a _ s
  obtain ⟨b, pb, hb⟩ := growing_paths hx (clamp_pow PowBound.arg a) s
  obtain ⟨c, hc, bd⟩ := ((Pace.const 2).mul pb).bound
  refine ⟨c, hc, fun J hJ f hf y hy hne ↦ ?_⟩
  obtain ⟨b1, bi⟩ := hb J
  rw [max_eq_right (one_le_two.trans hJ)] at bi
  refine (two_pow_neg_le (zero_le_one.trans b1) (bd J hJ)).trans
    ((log_bounds hne).mp (bi y (paths_of_individual ?_) (size_growing hf) hne)).1
  intro i
  obtain ⟨g, hg, hi⟩ := hy i
  exact ⟨g, size_growing hg, hi⟩

lemma assemblyStepGrowing : GrowingTransfer :=
  by intro _ _ _ hx; exact growing_branch hx

/-! ## Linear hybrid measures -/

lemma Pace.comp {f g : ℝ → ℝ} (hf : Pace f) (hg : Poly g) :
    Pace (fun x ↦ f (g x)) := by
  obtain ⟨u, hu, bu⟩ := hf
  exact ⟨_, (hu.comp g).trans hg, fun x ↦ bu (g x)⟩

def Depth (x : ι → ℂ) : Prop :=
  ∃ b : ℝ → ℝ, Pace b ∧ ∀ J : ℝ, 2 ≤ J →
    1 ≤ b J ∧ ∀ h : ℝ, 1 ≤ h → Bi x J ((2 : ℝ)^J) h (b J * h)

lemma linear_depth (hx : HasLinearHybridMeasure x) : Depth x := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨A, hA, hu⟩ := norm_aeval_qbar_le x
  let b := fun J ↦ boost c J * 2 + (A * J + (2 : ℝ)^J)
  have pb : Pace b := ((Pace.boosted c PowBound.arg).mul (Pace.const 2)).add
    (((Pace.const A).mul Pace.arg).add (Pace.pow_two PowBound.arg))
  refine ⟨b, pb, fun J hJ ↦ ?_⟩
  have hl : boost c J * 2 ≤ b J := le_add_of_nonneg_right (by positivity)
  have h1 := boost_ge c J
  have hr : A * J + (2 : ℝ)^J ≤ b J := le_add_of_nonneg_left (by positivity)
  rw [boost, max_eq_right (one_le_two.trans hJ)] at hl h1
  refine ⟨(one_le_mul_of_one_le_of_one_le h1 one_le_two).trans hl, ?_⟩
  intro h hh f hf hne
  have hh' := affineHeight_nonneg f.coeff
  rw [log_bounds hne]
  constructor
  · refine le_trans ?_ (hc J hJ f hf.deg hf.extDeg hne)
    rw [neg_mul]
    refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) (le_two_pow_neg _ (by positivity))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [hf.height]) (by positivity)
  · refine (hu hf).trans (exp_le_exp.mpr ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity))
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) hh) le_rfl

namespace Depth

omit [Finite ι] in
lemma linear (hx : Depth x) : HasLinearHybridMeasure x := by
  obtain ⟨b, pb, hb⟩ := hx
  obtain ⟨c, _, bd⟩ := ((Pace.const 2).mul pb).bound
  refine ⟨c, fun J hJ f hd he hne ↦ ?_⟩
  obtain ⟨b1, bi⟩ := hb J hJ
  have h := affineHeight_nonneg f.coeff
  rw [neg_mul]
  refine le_trans ?_ ((log_bounds hne).mp (bi (1 + _) (le_add_of_nonneg_right h)
    ⟨hd, he, le_add_of_nonneg_left zero_le_one⟩ hne)).1
  refine two_pow_neg_le (by positivity) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (bd J hJ) (by positivity)

omit [Finite ι] in
lemma finite (hx : Depth x) : HasFiniteMeasure x := by
  apply FixedBi.finite
  obtain ⟨b, _, hb⟩ := hx
  intro d
  let J := max 2 d
  have hJ : 2 ≤ J := le_max_left ..
  have dJ : d ≤ J := le_max_right ..
  obtain ⟨b1, bi⟩ := hb J hJ
  exact ⟨_, b1, fun h hh ↦ (bi h hh).mono dJ
    (dJ.trans (self_le_two_pow (by positivity))) le_rfl le_rfl⟩

omit [Finite ι] in
lemma hybrid (hx : Depth x) : HasHybridMeasure x := by
  obtain ⟨b, pb, hb⟩ := hx
  obtain ⟨c, _, bd⟩ :=
    ((Pace.const 2).mul (pb.mul (Pace.pow_two PowBound.arg))).bound
  refine ⟨c, fun J hJ f hd he hh hne ↦ ?_⟩
  obtain ⟨b1, bi⟩ := hb J hJ
  exact (two_pow_neg_le (by positivity) (bd J hJ)).trans
    ((log_bounds hne).mp (bi _ (one_le_rpow one_le_two (by positivity)) ⟨hd, he, hh⟩ hne)).1

lemma algebraic [Finite κ] {y : κ → ℂ} (hx : Depth x)
    (hy : ∀ j, IsAlgebraic (IntermediateField.adjoin qbar (Set.range x)) (y j)) :
    Depth y := by
  obtain ⟨b, pb, hb⟩ := hx
  obtain ⟨k, D, a, hd, ha, alg⟩ := Bi.algebraic hy
  let E := fun J ↦ max J D
  let F := fun J ↦ max 2 (max ((E J)^k) (E J * k))
  have e : Poly E := PowBound.arg.max (PowBound.const D)
  have f : Poly F :=
    (PowBound.const _).max ((e.pow k).max (e.mul (PowBound.const _)))
  refine ⟨_, (Pace.const a).mul ((pb.comp f).mul
    (Pace.poly ((e.pow k).mul (PowBound.const D)))), fun J _ ↦ ?_⟩
  obtain ⟨b1, bi⟩ := hb (F J) (le_max_left ..)
  have d1 := one_le_two.trans hd
  have dE : D ≤ E J := le_max_right ..
  have jE : J ≤ E J := le_max_left ..
  have k1 : 1 ≤ (E J)^k := one_le_pow₀ (d1.trans dE)
  refine ⟨one_le_mul_of_one_le_of_one_le ha (one_le_mul_of_one_le_of_one_le b1
    (one_le_mul_of_one_le_of_one_le k1 d1)), fun h hh ↦ ?_⟩
  have h1 := one_le_mul_of_one_le_of_one_le k1 (one_le_mul_of_one_le_of_one_le d1 hh)
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine (alg dE (dE.trans (self_le_two_pow (zero_le_one.trans (d1.trans dE))))
    (le_mul_of_one_le_right (by positivity) hh) (one_le_mul_of_one_le_of_one_le b1 h1) ?_).mono
    jE (rpow_le_rpow_of_exponent_le one_le_two jE)
    (le_mul_of_one_le_left (by positivity) d1) le_rfl
  refine (bi _ h1).mono (le_max_of_le_right (le_max_left ..)) ?_ le_rfl le_rfl
  rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  exact rpow_le_rpow_of_exponent_le one_le_two (le_max_of_le_right (le_max_right ..))

end Depth

omit [Finite ι] in
lemma hybrid_growing (hx : HasHybridMeasure x) : HasGrowingMeasure x := by
  obtain ⟨c, hc⟩ := hx
  refine ⟨c, fun J hJ f hd hb hne ↦ ?_⟩
  have h0 := zero_le_two.trans hJ
  have sz : IntMvSize J J f :=
    ⟨hd, fun i ↦ (hb i).trans (two_pow_le J h0)⟩
  have sa := IntMvSize.mvSize qbar sz h0
  have ev : aeval x (map (Int.castRingHom qbar) f) = aeval x f :=
    aeval_map_algebraMap qbar x f
  rw [← ev]
  exact hc J hJ _ sa.deg (sa.extDeg.trans (one_le_rpow one_le_two h0))
    (sa.height.trans (self_le_two_pow h0)) (by rwa [ev])

lemma size_log_bounds {u v h : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : 0 ≤ h) :
    let J := logb 2 (2 + u + v + h / log 2)
    1 ≤ J ∧ u ≤ (2 : ℝ)^J ∧ v ≤ (2 : ℝ)^J ∧ h ≤ (2 : ℝ)^J := by
  dsimp
  have : h ≤ h / log 2 := le_div_self hh log2_pos log2_le
  have hp : 0 < 2 + u + v + h / log 2 := by linarith
  rw [rpow_logb zero_lt_two one_lt_two.ne' hp, le_logb_iff_rpow_le one_lt_two hp, rpow_one]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

omit [Finite ι] in
lemma hybrid_quasi (hx : HasHybridMeasure x) : HasQuasiMeasure x := by
  obtain ⟨c, hc⟩ := hx
  intro d
  let D := fun J ↦ max 2 (max (d : ℝ) J)
  have hD : Poly D := (PowBound.const _).max ((PowBound.const _).max PowBound.arg)
  obtain ⟨a, ha, bd⟩ := (Pace.boosted c hD).qua
  refine ⟨a, ha, fun f hd hne ↦ ?_⟩
  let J := logb 2 (2 + (jointDegree f.coeff : ℝ) + affineHeight f.coeff / log 2)
  have h := size_log_bounds le_rfl (Nat.cast_nonneg (jointDegree f.coeff))
    (affineHeight_nonneg f.coeff)
  rw [add_zero] at h
  have jD : J ≤ D J := le_max_of_le_right (le_max_right ..)
  have d2 : 2 ≤ D J := le_max_left ..
  have ef := rpow_le_rpow_of_exponent_le one_le_two jD
  have w := bd J h.1
  rw [boost, max_eq_right (one_le_two.trans d2)] at w
  exact (rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg w)).trans
    (hc (D J) d2 f (le_max_of_le_right (le_max_of_le_left (Nat.cast_le.mpr hd)))
      (h.2.2.1.trans ef) (h.2.2.2.trans ef) hne)

/-! ## Univariate bound -/

omit [Finite ι] in
private lemma linear_cost (hx : HasQuasiMeasure x) {E H : ℝ → ℝ}
    (hE : Pace E) (hH : Pace H) :
    ∃ b, Pace b ∧ ∀ J, 0 ≤ b J ∧ ∀ f : MvPolynomial ι qbar,
      MvSize 1 (E J) (H J) f → aeval x f ≠ 0 → (2 : ℝ)^(-b J) ≤ ‖aeval x f‖ := by
  obtain ⟨c, hc, hb⟩ := hx 1
  obtain ⟨u, hu, bu⟩ := ((Pace.const 2).add hE).add (hH.mul (Pace.const (log 2)⁻¹))
  refine ⟨_, (Pace.pow_two ((PowBound.const c).mul (clamp_pow hu c))), fun J ↦
    ⟨by positivity, fun f hf hne ↦ ?_⟩⟩
  refine le_trans ?_ (hb f (Nat.cast_le_one.mp hf.deg) hne)
  refine rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg
    (rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left ?_ (by positivity))))
  let t := 2 + (jointDegree f.coeff : ℝ) + affineHeight f.coeff / log 2
  have tl : 1 ≤ t := by
    have hp := affineHeight_nonneg f.coeff
    have := log2_pos
    exact (one_le_two.trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  have tu : t ≤ (2 : ℝ)^(u J) := by
    refine le_trans ?_ ((le_abs_self _).trans (bu J))
    beta_reduce
    rw [← div_eq_mul_inv]
    exact add_le_add (add_le_add le_rfl hf.extDeg)
      (div_le_div_of_nonneg_right hf.height log2_pos.le)
  exact rpow_le_rpow (logb_nonneg one_lt_two tl)
    (((logb_le_iff_le_rpow one_lt_two (by positivity)).mpr tu).trans (le_max_right ..))
    (by positivity)


omit [Finite ι] in
private lemma size_const (a : qbar) :
    MvSize 1 (minpoly ℚ a).natDegree (height a) (C (σ := ι) a) := by
  classical
  let y : Unit → qbar := fun _ ↦ a
  have h (i) : coeff (σ := ι) i (C a) ∈ insert 0 (Set.range y) := by
    rw [coeff_C_apply]
    split
    · exact .inr ⟨(), rfl⟩
    · exact .inl rfl
  rw [← jointDegree_const (ι := Unit)]
  exact ⟨by simp, Nat.cast_le.mpr (jointDegree_le_allow_zero (Set.finite_range y) h),
    affineHeight_le_allow_zero (Set.finite_range y) h⟩

private lemma factors {B : ℝ} (hB : 1 ≤ B) {p : Polynomial qbar}
    (hp : p ≠ 0) (hd : p.natDegree ≤ B)
    (he : jointDegree p.coeff ≤ B) (hh : affineHeight p.coeff ≤ B) :
    MvSize 1 (B * B) (2 + B) (C (σ := Unit) p.leadingCoeff) ∧
      ∀ a ∈ p.roots, MvSize 1 (B * B) (2 + B) (X () - C a) := by
  have h0 := zero_le_one.trans hB
  constructor
  · refine (size_const _).mono le_rfl ?_ ?_
    · exact (Nat.cast_le.mpr (minpoly_degree_le_jointDegree p.finite_range_coeff _)).trans
        (he.trans (le_mul_of_one_le_right h0 hB))
    · exact (height_le_affineHeight p.finite_range_coeff _).trans
        (hh.trans (le_add_of_nonneg_left zero_le_two))
  · intro a ha
    have hr := (Polynomial.mem_roots hp).mp ha
    refine ((MvSize.var ()).sub (size_const _)).mono le_rfl ?_ ?_
    · rw [one_mul]
      refine (Nat.cast_le.mpr (minpoly_degree_root_le hp hr)).trans ?_
      rw [Nat.cast_mul]
      exact mul_le_mul he hd (Nat.cast_nonneg _) h0
    · have := (height_root_le hp hr).trans
        (add_le_add log2_le ((projectiveHeight_le_affineHeight _).trans hh))
      linarith [log2_le]

private lemma product_cost {α : Type*} (s : Multiset α) (f : α → ℂ) (b : ℝ)
    (hf : ∀ i ∈ s, f i ≠ 0 → (2 : ℝ)^(-b) ≤ ‖f i‖) (hne : (s.map f).prod ≠ 0) :
    (2 : ℝ)^(-(s.card * b)) ≤ ‖(s.map f).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hne ⊢
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add_rev,
      rpow_add zero_lt_two, norm_mul]
    exact mul_le_mul (hf i (by simp) (left_ne_zero_of_mul hne))
      (ih (fun j hj ↦ hf j (Multiset.mem_cons.mpr (.inr hj))) (right_ne_zero_of_mul hne))
      (by positivity) (norm_nonneg _)

private lemma univ_cost {B b : ℝ} (hB : 1 ≤ B) (hb : 0 ≤ b) {p : Polynomial qbar}
    (hd : p.natDegree ≤ B)
    (he : jointDegree p.coeff ≤ B) (hh : affineHeight p.coeff ≤ B)
    {z : ℂ} (hne : Polynomial.aeval z p ≠ 0)
    (cost : ∀ f : MvPolynomial Unit qbar, MvSize 1 (B * B) (2 + B) f →
      aeval (fun _ ↦ z) f ≠ 0 → (2 : ℝ)^(-b) ≤ ‖aeval (fun _ ↦ z) f‖) :
    -logb 2 ‖Polynomial.aeval z p‖ ≤ (1 + B) * b := by
  have hp : p ≠ 0 := fun h ↦ hne (by rw [h, map_zero])
  obtain ⟨hlead, hroots⟩ := factors hB hp hd he hh
  rw [neg_le, le_logb_iff_rpow_le one_lt_two (norm_pos_iff.mpr hne)]
  let f := fun a : qbar ↦ z - algebraMap qbar ℂ a
  have sp := IsAlgClosed.splits p
  have fac : Polynomial.aeval z p =
      algebraMap qbar ℂ p.leadingCoeff * (p.roots.map f).prod := by
    conv_lhs => rw [sp.eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map]
    simp [f]
  rw [fac] at hne ⊢
  rw [add_mul, one_mul, neg_add, rpow_add zero_lt_two, norm_mul]
  have cl := cost _ hlead
  rw [aeval_C] at cl
  refine mul_le_mul (cl (left_ne_zero_of_mul hne)) ?_ (by positivity) (norm_nonneg _)
  have cc (a) (ha : a ∈ p.roots) : f a ≠ 0 → (2 : ℝ)^(-b) ≤ ‖f a‖ := by
    have := cost _ (hroots a ha)
    rw [map_sub, aeval_X, aeval_C] at this
    exact this
  refine le_trans ?_ (product_cost _ _ _ cc (right_ne_zero_of_mul hne))
  rw [← sp.natDegree_eq_card_roots]
  exact rpow_le_rpow_of_exponent_le one_le_two
    (neg_le_neg (mul_le_mul_of_nonneg_right hd hb))

lemma quasi_univariate {z : ℂ} (hz : HasQuasiMeasure (fun _ : Unit ↦ z)) :
    HasQuasiUnivariateMeasure z := by
  have e := Pace.pow_two PowBound.arg
  obtain ⟨b, pb, hb⟩ := linear_cost hz (e.mul e) ((Pace.const 2).add e)
  obtain ⟨c, hc, bd⟩ := (((Pace.const 1).add e).mul pb).qua
  refine ⟨c, hc, fun p hne ↦ ?_⟩
  have hl := size_log_bounds (Nat.cast_nonneg p.natDegree) (Nat.cast_nonneg _)
    (affineHeight_nonneg p.coeff)
    (v := (jointDegree p.coeff : ℝ))
  let J := logb 2 (2 + (p.natDegree : ℝ) + (jointDegree p.coeff : ℝ) +
    affineHeight p.coeff / log 2)
  obtain ⟨hJ, hd, he, hh⟩ := hl
  exact (univ_cost (one_le_rpow one_le_two (zero_le_one.trans hJ))
    (hb J).1 hd he hh hne (hb J).2).trans (bd J hJ)

lemma assemblyStepHybrid : HybridTransfer where
  of_algebraic hx hy := ((linear_depth hx).algebraic hy).linear
  adjoin := by
    intro s hs κ _ y hy
    obtain ⟨ι, _, x, hx, ha⟩ := generators_of_mem hy
    exact ((linear_depth (hs ι x hx)).algebraic ha).linear
  algebraicClosure := by
    intro F hs κ _ y hy
    obtain ⟨ι, _, x, hx, ha⟩ := generators_of_alg_mem qbar hy
    exact ((linear_depth (hs ι x hx)).algebraic ha).linear
  hasFiniteMeasure hx := (linear_depth hx).finite
  hasHybridMeasure hx := (linear_depth hx).hybrid
  hasQuasiMeasure := hybrid_quasi
  hasGrowingMeasure := hybrid_growing
  univariate := quasi_univariate

end OAI.NumberTheory.Transcendence.Arith.Dioph
