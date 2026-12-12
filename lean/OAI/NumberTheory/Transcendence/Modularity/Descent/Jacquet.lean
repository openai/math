module

import Mathlib.GroupTheory.DoubleCoset

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAPI
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic

/-!
# A normalized Jacquet integral

For local principal series this constructs a Whittaker functional,
taking Haar volume 1 on ℤq. We make compact support by taking a
difference of translates (of the function restricted to the open
Bruhat cell). We compute it on a spherical vector. Also the key
integrality lemma: integrating locally constant, compactly supported
families respects any subring of complex families if q is invertible there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Descent

open Filter
open scoped Classical

open Arith Arith.Local
open Nat (Primes)

open MeasureTheory

open GLq

variable (q : Primes)

namespace LocalHaar

/-- Compact unit ball. -/
def ball : TopologicalSpace.PositiveCompacts ℚ_[q] :=
  ⟨⟨Metric.closedBall 0 1, isCompact_closedBall ..⟩,
    ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one)⟩⟩

lemma mem_ball (x : ℚ_[q]) : x ∈ ball q ↔ ‖x‖ ≤ 1 := by
  change dist x 0 ≤ 1 ↔ _
  rw [dist_zero_right]

scoped instance : MeasurableSpace ℚ_[q] := borel _
scoped instance : BorelSpace ℚ_[q] := ⟨rfl⟩

abbrev μ := Measure.addHaarMeasure (ball q)

def unitInd (x : ℚ_[q]) : ℂ := if ‖x‖ ≤ 1 then 1 else 0

lemma unitInd_eq :
    unitInd q = (ball q : Set ℚ_[q]).indicator (fun _ => (1 : ℂ)) := by
  funext x
  simp [unitInd, Set.indicator, mem_ball]

lemma integrable_unitInd : Integrable (unitInd q) (μ q) := by
  rw [unitInd_eq, integrable_indicator_iff (ball q).isCompact.measurableSet]
  exact integrableOn_const (by rw [μ, Measure.addHaarMeasure_self]; simp)

lemma integral_unitInd : ∫ x, unitInd q x ∂(μ q) = 1 := by
  rw [unitInd_eq, integral_indicator (ball q).isCompact.measurableSet, setIntegral_const]
  simp [Measure.real, μ, Measure.addHaarMeasure_self]

variable {q}

private lemma eventually_periodic {A : Type} [Zero A] {f : ℚ_[q] → A}
    (lc : IsLocallyConstant f) (cs : HasCompactSupport f) :
    ∀ᶠ n : ℕ in atTop, Function.Periodic f ((q.val : ℚ_[q]) ^ n) := by
  let : UniformSpace A := ⊥
  obtain ⟨ε, hε, H⟩ := Metric.mem_uniformity_dist.mp
    (cs.uniformContinuous_of_continuous lc.continuous
      (show {p : A × A | p.1 = p.2} ∈ uniformity A by exact Set.Subset.rfl))
  have lt : ‖(q.val : ℚ_[q])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast q.prop.one_lt)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).eventually
    (gt_mem_nhds hε)] with n hn
  exact fun x => H (a := x + _) (b := x) (by simpa [dist_eq_norm] using hn)

private lemma constant_coset {f : ℚ_[q] → ℂ} (cf : Continuous f)
    (per : Function.Periodic f 1) {x y : ℚ_[q]} (h : ‖x-y‖ ≤ 1) : f x = f y := by
  suffices ∀ z : ℤ_[q], f (y+z) = f y by
    simpa using this ⟨_, h⟩
  intro z
  refine PadicInt.denseRange_natCast.induction_on z ?_ fun n => ?_
  · exact isClosed_eq (cf.comp (continuous_const.add continuous_subtype_val)) continuous_const
  · simpa using per.nsmul n y

private lemma finite_sum {s : Set ℚ_[q]} (hs : IsCompact s) :
    ∃ t : Finset ℚ_[q], ∀ (f : ℚ_[q] → ℂ), Continuous f →
      Function.Periodic f 1 → Function.support f ⊆ s →
      (∫ x, f x ∂(μ q)) = ∑ y ∈ t, f y := by
  let : TopologicalSpace (Subtype s) :=
    TopologicalSpace.induced (Subtype.val : Subtype s → ℚ_[q]) inferInstance
  have : CompactSpace (Subtype s) := isCompact_iff_compactSpace.mp hs
  have fin := ((lc_ψ q).comp_continuous (continuous_subtype_val (p := s))).range_finite
  let r := Function.invFun (ψ q)
  let t := fin.toFinset.image r
  have rep {x} (hx : x ∈ t) : r (ψ q x) = x := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨x, hx⟩ := fin.mem_toFinset.mp hz
    exact congrArg _ (Function.invFun_eq ⟨x.val, hx⟩)
  refine ⟨t, fun f cf per supp => ?_⟩
  have formula x : f x = ∑ y ∈ t, f y * unitInd q (x-y) := by
    have close : ‖x - r (ψ q x)‖ ≤ 1 :=
      (ψ_eq q _ _).mp (Function.invFun_eq ⟨x, rfl⟩).symm
    rw [Finset.sum_eq_single (r (ψ q x))]
    · rw [unitInd, ite_eq_left close, mul_one]
      exact constant_coset cf per close
    · intro y hy hne
      rw [unitInd, ite_eq_right, mul_zero]
      rw [← ψ_eq]
      intro he
      rw [he, rep hy] at hne
      exact hne rfl
    · intro hn
      rw [← constant_coset cf per close]
      have : f x = 0 := by
        by_contra h
        exact hn (Finset.mem_image_of_mem r (fin.mem_toFinset.mpr ⟨⟨x, supp h⟩, rfl⟩))
      rw [this, zero_mul]
  conv_lhs => enter [2, x]; rw [formula]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_sub_right_eq_self, integral_unitInd, mul_one]
  · intro y _
    simp_rw [sub_eq_add_neg]
    exact ((integrable_unitInd q).comp_add_right _).const_mul _

/-- Integral values in families, for q invertible in the value ring. -/
lemma integral_mem {ι : Type} [Finite ι] (S : Subring (ι → ℂ))
    (inv : (fun _ => (q.val : ℂ)⁻¹) ∈ S)
    (f : ι → ℚ_[q] → ℂ)
    (lc : ∀ i, IsLocallyConstant (f i))
    (cs : ∀ i, HasCompactSupport (f i))
    (mem : ∀ x, (fun i => f i x) ∈ S) :
    (fun i => ∫ x, f i x ∂(μ q)) ∈ S := by
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun i => eventually_periodic (lc i) (cs i)).exists
  let N := q.val ^ n
  let g i x := ∑ k ∈ Finset.range N, f i (x + k)
  have cg i : Continuous (g i) :=
    continuous_finsetSum _ fun _ _ => (lc i).continuous.comp (continuous_id.add continuous_const)
  have per i : Function.Periodic (g i) 1 := by
    intro x
    have h := Finset.sum_range_succ' (fun k => f i (x+k)) N
    rw [Finset.sum_range_succ, show (N:ℚ_[q])=_ from Nat.cast_pow .., hn i x, Nat.cast_zero,
      add_zero] at h
    simp_rw [Nat.cast_add, Nat.cast_one, add_comm _ (1:ℚ_[q]), ← add_assoc] at h
    exact add_right_cancel h.symm
  have sg i : HasCompactSupport (g i) := by
    rw [show g i = ∑ k ∈ Finset.range N, (fun x => f i (x+k)) by ext; simp [g]]
    exact HasCompactSupport.finset_sum fun k _ => (cs i).comp_homeomorph (Homeomorph.addRight (k:ℚ_[q]))
  obtain ⟨t, ht⟩ := finite_sum (isCompact_iUnion (f := fun i => tsupport (g i)) sg)
  convert mul_mem (pow_mem inv n) (sum_mem (t := t) fun y _ =>
    sum_mem (t := Finset.range N) fun k _ => mem (y + k)) using 1
  funext i
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply]
  rw [← ht (g i) (cg i) (per i) ((subset_tsupport _).trans (Set.subset_iUnion (fun i => tsupport (g i)) i))]
  unfold g
  rw [integral_finsetSum]
  · simp_rw [integral_add_right_eq_self]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (N:ℂ)=_ from Nat.cast_pow .., inv_pow, inv_mul_cancel_left₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr q.prop.ne_zero)
  · exact fun _ _ => ((lc i).continuous.integrable_of_hasCompactSupport (cs i)).comp_add_right _

end LocalHaar

namespace Jacquet

open LocalHaar

def c : ℚ_[q] := (q.val : ℚ_[q])⁻¹

lemma one_lt (q : Primes) : 1 < (q.val : ℝ) := by exact_mod_cast q.prop.one_lt

lemma norm_c : ‖c q‖ = (q.val : ℝ) := by rw [c, norm_inv, Padic.norm_p, inv_inv]

lemma denom_ne : ψ q (c q) - 1 ≠ 0 := by
  rw [Ne, sub_eq_zero, ψ_one, norm_c]
  exact (one_lt q).not_ge

def scalar (x : ℚ_[q]) : ℂ := (ψ q (c q) - 1)⁻¹ * ψ q (-x)

variable {q} {α β : X q}

def integrand (f : PS α β) (x : ℚ_[q]) : ℂ :=
  scalar q x * (f.val (w q * n q (x+c q)) - f.val (w q * n q x))

lemma lc (f : PS α β) : IsLocallyConstant (integrand f) := by
  have : IsLocallyConstant (scalar q) :=
    (.mul (.const _) ((lc_ψ q).comp_continuous continuous_neg))
  exact this.mul ((f.prop.1.comp_continuous (by fun_prop)).sub
    (f.prop.1.comp_continuous (by fun_prop)))

private lemma at_n (f : PS α β) (x) : f.val (n q x) = f.val 1 := by
  let b : B q := ⟨n q x, by simp [G2.mem_B]⟩
  change f.val b = _
  rw [← mul_one (b:GLq q), ps_eval_B, psChar_apply,
    show tl q b = 1 by simp [Units.ext_iff, b],
    show br q b = 1 by simp [Units.ext_iff, b]]
  simp

variable [Principal]

lemma cs (f : PS α β) : HasCompactSupport (integrand f) := by
  let g := (PS α β).ρ (n q (c q)) f - f
  have gval x : g.val x = f.val (x*n q (c q)) - f.val x := rfl
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
  filter_upwards [Principal.open_cut g (by rw [gval, one_mul, at_n, sub_self])] with x hx
  simp [integrand, AddChar.map_add_eq_mul, ← mul_assoc, ← gval, hx]

lemma integrable (f : PS α β) : Integrable (integrand f) (μ q) :=
  (lc f).continuous.integrable_of_hasCompactSupport (cs f)

/-- Jacquet integral, normalized with volume of ℤq equal to one. -/
def J (α β : X q) : PS α β →ₗ[ℂ] ℂ where
  toFun f := ∫ x, integrand f x ∂(μ q)
  map_add' f g := by
    rw [← integral_add (integrable f) (integrable g)]
    congr 1
    funext x
    simp [integrand]
    ring
  map_smul' a f := by
    rw [RingHom.id_apply, ← integral_smul]
    congr 1
    funext x
    simp [integrand]
    ring

lemma J_def (f : PS α β) : J α β f = ∫ x, integrand f x ∂(μ q) := rfl

lemma J_n (f : PS α β) (y) :
    J α β ((PS α β).ρ (n q y) f) = ψ q y * J α β f := by
  have h x : integrand ((PS α β).ρ (n q y) f) x = ψ q y * integrand f (x+y) := by
    rw [integrand, ps_eval_ρ, ps_eval_ρ, mul_assoc, mul_assoc (w q),
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_right_comm x (c q),
      integrand, ← mul_assoc (ψ q y)]
    simp [scalar, mul_left_comm (ψ q y), ← AddChar.map_add_eq_mul]
  rw [J_def, J_def, funext h, integral_const_mul, integral_add_right_eq_self]

section Spherical

variable {f : PS α β} (hv : ∀ k ∈ K q, f.val k = 1)
  (hu : BothUnram α β)

include hv hu

omit [Principal] in
private lemma eval_large {x : ℚ_[q]} (hx : 1 < ‖x‖) :
    f.val (w q * n q x) =
      (α (πq q) / (q.val * β (πq q))) ^ (-x.valuation) := by
  have ne : x ≠ 0 := by rintro rfl; norm_num at hx
  let X := Units.mk0 x ne
  let g := w q * n q x * l q (-x⁻¹)
  have mat : g.val = !![x⁻¹, -1;0, x] := by
    simp [g, ne]
  let b : B q := ⟨g, by rw [G2.mem_B]; simp [mat]⟩
  have eq : w q * n q x = b.val * l q x⁻¹ := by
    simp [b, g, AddChar.map_neg_eq_inv]
  have tlb : tl q b = X⁻¹ := by simp [Units.ext_iff, b, X, mat]
  have brb : br q b = X := by simp [Units.ext_iff, b, X, mat]
  rw [eq, ps_eval_B, hv _ (by simpa using inv_le_one_of_one_le₀ hx.le), psChar_apply, tlb, brb,
    map_inv (ν q), map_inv α, ν_apply, X_split q α X, X_split q β X,
    hu.1, hu.2, ordq_def]
  simp [X, div_eq_mul_inv, mul_zpow]
  rw [mul_right_comm]

lemma spherical :
    J α β f = 1 - α (πq q) / (q.val * β (πq q)) := by
  let d := α (πq q) / (q.val * β (πq q))
  change J α β f = 1 - d
  have mono := zpow_right_strictMono₀ (one_lt q)
  have val {x : ℚ_[q]} (h : 1 < ‖x‖) :
      ‖x‖ = (q.val : ℝ) ^ (-x.valuation) :=
    Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.mp (zero_lt_one.trans h).ne')
  have small (x : ℚ_[q]) (h : ‖x‖ ≤ q.val) :
      f.val (w q * n q x) = d + (1-d) * unitInd q x := by
    rw [unitInd]
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · rw [hv _ (mul_mem (w_mem_K q) ((n_mem_K q x).mpr hx)), ite_eq_left hx]
      ring
    have hp : 0 < -x.valuation := mono.lt_iff_lt.mp (by rw [zpow_zero, ← val hx]; exact hx)
    have hb : -x.valuation ≤ 1 := mono.le_iff_le.mp (by rw [zpow_one, ← val hx]; exact h)
    rw [eval_large hv hu hx, show -x.valuation=1 by omega, zpow_one, ite_eq_right hx.not_ge, mul_zero, add_zero]
  have diff (x) :
      f.val (w q * n q (x+c q)) - f.val (w q * n q x) =
        (1-d) * (unitInd q (x+c q) - unitInd q x) := by
    rcases le_or_gt ‖x‖ (q.val : ℝ) with hx | hx
    · rw [small _ ((IsUltrametricDist.norm_add_le_max ..).trans (max_le hx (norm_c q).le)),
        small _ hx]
      ring
    have eq : ‖x+c q‖ = ‖x‖ := by
      have h := lt_of_eq_of_lt (norm_c q) hx
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]
    have hx' := (one_lt q).trans hx
    have hy : 1 < ‖x+c q‖ := eq.symm ▸ hx'
    rw [eval_large hv hu hy, eval_large hv hu hx',
      mono.injective ((val hy).symm.trans (eq.trans (val hx'))),
      unitInd, unitInd, eq, sub_self, sub_self, mul_zero]
  have psi (x y : ℚ_[q]) :
      ψ q (-x) * unitInd q (x+y) = ψ q y * unitInd q (x+y) := by
    rw [unitInd]
    split
    · rename_i h
      rw [(ψ_eq q (-x) y).mpr (by rwa [← neg_add', norm_neg])]
    · simp
  have psi0 (x) : ψ q (-x) * unitInd q x = unitInd q x := by simpa using psi x 0
  have int (x) :
      integrand f x = (ψ q (c q)-1)⁻¹ * ((1-d) * (ψ q (c q) * unitInd q (x+c q) - unitInd q x)) := by
    rw [integrand, diff, scalar, mul_assoc, mul_left_comm (ψ q (-x)), mul_sub (ψ q (-x)), psi, psi0]
  rw [J_def, funext int, integral_const_mul, integral_const_mul,
    integral_sub (((integrable_unitInd q).comp_add_right _).const_mul _) (integrable_unitInd q),
    integral_const_mul, integral_add_right_eq_self, integral_unitInd, mul_one,
    mul_comm (1-d), inv_mul_cancel_left₀ (denom_ne q)]

end Spherical

end Jacquet

variable {p q : Primes}

lemma pnorm_other_prime (hne : q ≠ p) : pnorm p (q.val : ℂ) = 1 :=
  (Red.natCast p q.val).pnorm_eq_one fun h => hne (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp ((ZMod.natCast_eq_zero_iff ..).mp h)).symm)

lemma integral_inv_prime (hne : q ≠ p) : Integral p (q.val : ℂ)⁻¹ := by
  rw [Integral, map_inv₀, pnorm_other_prime hne, inv_one]

lemma integral_ν (hne : q ≠ p) (x) : Integral p (ν q x) := by
  rw [Integral, ν_apply, map_zpow₀, map_inv₀, pnorm_other_prime hne, inv_one, one_zpow]

lemma pnorm_ψ (p : Primes) (x) : pnorm p (ψ q x) = 1 := by
  have h : Tendsto (fun n : ℕ => (q.val : ℚ_[q]) ^ n * x) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((norm_q q).trans_lt (r_lt q))).mul_const x
  obtain ⟨n, hn⟩ := ((h.norm).eventually (ge_mem_nhds (show ‖(0:ℚ_[q])‖ < 1 by simp))).exists
  refine (pow_left_inj₀ ((pnorm p).nonneg _) zero_le_one (pow_ne_zero n q.prop.ne_zero)).mp ?_
  rw [← map_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow, (ψ_one q _).mpr hn, map_one, one_pow]

namespace Jacquet

open LocalHaar

lemma denom_pnorm (hne : q ≠ p) : pnorm p (ψ q (c q) - 1) = 1 := by
  have hi : Integral p (ψ q (c q)) := (pnorm_ψ ..).le
  apply (hi.sub (Integral.one p)).le.antisymm
  by_contra! h
  have geo : ψ q (c q) ^ q.val = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, c, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr q.prop.ne_zero), ψ_one, norm_one]
  change Close p _ _ at h
  have s := Close.sum (s := Finset.range q.val) (fun i _ => h.pow i hi)
  rw [geom_sum_eq (sub_ne_zero.mp (denom_ne q)), geo] at s
  simpa [Close, pnorm_other_prime hne] using s.symm

lemma integral_scalar (hne : q ≠ p) (x) : Integral p (scalar q x) := by
  rw [Integral, scalar, map_mul, map_inv₀, denom_pnorm hne, pnorm_ψ, inv_one, mul_one]

/-- Paired integrality lemma. The two vectors can live in swapped
principal series. If the sum of values is an integral function of
the family index (at every g), so is the sum of Jacquet functionals. -/
lemma pair_mem [Principal] {ι : Type} [Finite ι] (hne : q ≠ p)
    (S : Subring (ι → ℂ))
    (base : ∀ {x}, Integral p x → (fun _ => x) ∈ S)
    {α β : ι → X q}
    (f : ∀ i, PS (α i) (β i))
    (g : ∀ i, PS (β i) (α i))
    (mem : ∀ x, (fun i => (f i).val x + (g i).val x) ∈ S) :
    (fun i => J _ _ (f i) + J _ _ (g i)) ∈ S := by
  let F i x := integrand (f i) x + integrand (g i) x
  have val x : (fun i => F i x) ∈ S := by
    convert mul_mem (base (integral_scalar hne x))
      (sub_mem (mem (w q * n q (x+c q))) (mem (w q * n q x))) using 1
    funext i
    simp only [F, integrand, Pi.mul_apply, Pi.sub_apply]
    ring
  convert integral_mem S (base (integral_inv_prime hne)) F
    (fun i => (lc (f i)).add (lc (g i))) (fun i => (cs (f i)).add (cs (g i))) val using 1
  funext i
  exact (integral_add (integrable (f i)) (integrable (g i))).symm

end Jacquet

/-! ## Compatible sections in tame principal series -/

namespace Sections

private lemma transversal {G : Type} [Group G] (B H K : Subgroup G)
    (iw : ∀ g : G, ∃ (b : B) (k : K), g = b.val * k.val) :
    ∃ S : Set G, S ⊆ K ∧ ∀ g : G, ∃! s : S, ∃ (b : B) (h : H), g = b.val * s.val * h.val := by
  have ex (d : DoubleCoset.Quotient (B:Set G) H) : ∃ g : G, g ∈ K ∧ DoubleCoset.mk B H g = d := by
    obtain ⟨b, k, e⟩ := iw d.out
    exact ⟨k, k.prop, Eq.trans (DoubleCoset.eq.mpr
      ⟨b, b.prop, 1, H.one_mem, by rw [mul_one]; exact e⟩) (DoubleCoset.out_eq' d)⟩
  choose s ks ds using ex
  refine ⟨Set.range s, Set.range_subset_iff.mpr ks, fun g => ?_⟩
  obtain ⟨b, hb, h, hh, e⟩ := DoubleCoset.eq.mp (ds (DoubleCoset.mk B H g))
  refine ⟨⟨_, ⟨_, rfl⟩⟩, ⟨⟨_, hb⟩, ⟨_, hh⟩, e⟩, ?_⟩
  rintro ⟨_, d, rfl⟩ ⟨b', h', e'⟩
  exact Subtype.ext (congrArg s ((ds d).symm.trans (DoubleCoset.eq.mpr
    ⟨b', b'.prop, h', h'.prop, e'⟩)))

def Tame (α : X q) : Prop := ∃ χ, iner q α = tame q χ

lemma tame_of_unram {α : X q} (h : iner q α = 1) : Tame α :=
  ⟨1, h.trans (map_one (tame q)).symm⟩

private lemma b_units {b : B q} (hb : b.val ∈ K q) :
    tl q b ∈ (uq q).range ∧ br q b ∈ (uq q).range := by
  have aux (x : B q →* ℚ_[q]ˣ) (hx : ∀ (b : B q), b.val ∈ K q → ‖(x b).val‖ ≤ 1) :
      x b ∈ (uq q).range := by
    have h := hx b⁻¹ (inv_mem hb)
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h
    exact (uq_range ..).mpr ((hx b hb).antisymm
      ((inv_le_one₀ (norm_pos_iff.mpr (x b).ne_zero)).mp h))
  constructor
  · exact aux _ fun b h => by rw [G2.val_tl]; exact ((mem_K ..).mp h).1 ..
  · exact aux _ fun b h => by rw [G2.val_br]; exact ((mem_K ..).mp h).1 ..

private lemma char_one {b : B q} {α β : X q}
    (hb : b.val ∈ K q)
    (h : BothUnram α β ∨ Tame α ∧ Tame β ∧ b.val ∈ Kp q 1) : psChar α β b = 1 := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := b_units hb
  rw [psChar_apply, ← hx, ← hy, ← iner_apply, iner_ν, ← iner_apply q α,
    ← iner_apply q β]
  rcases h with hu | ⟨⟨χ, hχ⟩, ⟨ξ, hξ⟩, h⟩
  · simp [hu.1, hu.2]
  have small := ((mem_Kp ..).mp h).2
  have rx : rf q x = rf q 1 := by
    rw [rf_eq, hx, G2.val_tl]
    simpa using small 0 0
  have ry : rf q y = rf q 1 := by
    rw [rf_eq, hy, G2.val_br]
    simpa using small 1 1
  simp [hχ, hξ, tame_apply, rx, ry]

lemma exists_sections [Principal]
    (iw : ∀ g : GLq q, ∃ (b : B q) (k : K q), g = b.val * k.val) :
    ∃ σ : GLq q → B q,
      ∀ (α β : X q), Tame α → Tame β →
      ∃ f : PS α β, f ∈ (PS α β).Fixed (Kp q 1) ∧
        (∀ g, f.val g = psChar α β (σ g)) ∧
        (BothUnram α β → f ∈ (PS α β).Fixed (K q) ∧ ∀ k ∈ K q, f.val k = 1) := by
  obtain ⟨S, sub, rep⟩ := transversal (B q) (Kp q 1) (K q) iw
  choose s b h e using show ∀ g, ∃ (s:S) (b:B q) (h:Kp q 1),
    g = b.val * s.val * h.val from fun g => (rep g).exists
  refine ⟨b, fun α β ha hb => ?_⟩
  obtain ⟨f, fix, one⟩ := Principal.exists_const (α := α) (β := β) (Kp q 1) (isOpen_Kp ..)
    S rep (fun s b he =>
      let hm := (Subgroup.mem_normalizer_iff''.mp (Kp_normal q 1 (sub s.prop)) _).mpr he
      char_one (Kp_le _ _ hm) (.inr ⟨ha, hb, hm⟩))
  have val g : f.val g = psChar α β (b g) := by
    conv_lhs => rw [e g, ← ps_eval_ρ, Rep.mem_Fixed _ |>.mp fix _ (h g).prop, ps_eval_B, one, mul_one]
  refine ⟨f, fix, val, fun hu => ?_⟩
  have norm k (hk : k ∈ K q) : f.val k = 1 := by
    rw [val]
    apply char_one _ (.inl hu)
    rw [e k] at hk
    exact ((K q).mul_mem_cancel_right (sub (s k).prop)).mp
      (((K q).mul_mem_cancel_right (Kp_le q 1 (h k).prop)).mp hk)
  refine ⟨(Rep.mem_Fixed _).mpr fun x hx => Subtype.ext (funext fun g => ?_), norm⟩
  obtain ⟨b', k, rfl⟩ := iw g
  rw [ps_eval_ρ, mul_assoc, ps_eval_B, ps_eval_B, norm _ (mul_mem k.prop hx), norm _ k.prop]

end Sections

open Jacquet Sections

/-- The gap as a complex scalar, from local parameters. -/
def localGap (α β : X q) : ℂ :=
  q.val * (α (πq q) + β (πq q))^2 * (α (πq q) * β (πq q))⁻¹ - (q.val+1)^2

lemma localGap_symm (α β : X q) : localGap β α = localGap α β := by
  unfold localGap
  rw [add_comm (β _), mul_comm (β _)]

lemma localGap_steinberg (α : X q) : localGap α (α / ν q) = 0 := by
  have hα := α.ne_zero (πq q)
  have hq : (q.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.prop.ne_zero
  rw [localGap, SmChar.div_apply, ν_πq, div_inv_eq_mul]
  field_simp
  ring

namespace Jacquet

variable [Principal]

/-- Section of principal series, scaled to Jacquet value gap squared in
the unramified case. -/
structure Scaled {α β : X q} (f : PS α β) : Prop where
  fixed : f ∈ (PS α β).Fixed (Kp q 1)
  zero : localGap α β = 0 → f = 0
  spherical : BothUnram α β → f ∈ (PS α β).Fixed (K q) ∧ J α β f = localGap α β ^ 2

private def scale (α β : X q) : ℂ :=
  localGap α β * (q.val * (β (πq q) * (α (πq q))⁻¹ - q.val))

private lemma exists_scaled
    (iw : ∀ g : GLq q, ∃ (b : B q) (k : K q), g = b.val * k.val) :
    ∃ σ : GLq q → B q,
      ∀ (α β : X q), Tame α → Tame β →
      ∃ f : PS α β, Scaled f ∧ (∀ g, f.val g = scale α β * psChar α β (σ g)) := by
  obtain ⟨σ, h⟩ := exists_sections iw
  refine ⟨σ, fun α β ha hb => ?_⟩
  obtain ⟨f, hf, v, norm⟩ := h α β ha hb
  refine ⟨scale α β • f, ⟨Submodule.smul_mem _ _ hf, ?_, ?_⟩, fun y => ?_⟩
  · intro h
    simp [scale, h]
  · intro hu
    refine ⟨Submodule.smul_mem _ _ (norm hu).1, ?_⟩
    have hα := α.ne_zero (πq q)
    have hβ := β.ne_zero (πq q)
    have hq : (q.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.prop.ne_zero
    rw [map_smul, spherical (norm hu).2 hu, smul_eq_mul, scale, mul_assoc, sq (localGap α β)]
    congr 1
    unfold localGap
    field_simp
    ring
  · rw [← v]
    rfl

/-- In a tame family where symmetric monomials and gap are testers,
produce scaled sections on each of the two ordered pairs so that
the sum of their Whittaker functions takes values in the tester ring. -/
theorem exists_pair {ι : Type} [Finite ι]
    (iw : ∀ g : GLq q, ∃ (b : B q) (k : K q), g = b.val * k.val)
    (hne : q ≠ p) (S : Subring (ι → ℂ))
    (base : ∀ {x}, Integral p x → (fun _ => x) ∈ S)
    (α β : ι → X q) (ha : ∀ i, Tame (α i)) (hb : ∀ i, Tame (β i))
    (sym : ∀ x y, (fun i => α i x * β i y + β i x * α i y) ∈ S)
    (gap : (fun i => localGap (α i) (β i)) ∈ S) :
    ∃ (f : ∀ i, PS (α i) (β i)) (g : ∀ i, PS (β i) (α i)),
      (∀ i, Scaled (f i)) ∧ (∀ i, Scaled (g i)) ∧
      ∀ x, (fun i => J _ _ ((PS _ _).ρ x (f i)) + J _ _ ((PS _ _).ρ x (g i))) ∈ S := by
  obtain ⟨σ, h⟩ := exists_scaled iw
  choose f sf vf using fun i => h (α i) (β i) (ha i) (hb i)
  choose g sg vg using fun i => h (β i) (α i) (hb i) (ha i)
  refine ⟨f, g, sf, sg, fun x =>
    pair_mem hne S base (fun i => (PS _ _).ρ x (f i)) (fun i => (PS _ _).ρ x (g i)) fun y => ?_⟩
  let u := tl q (σ (y*x))
  let v := br q (σ (y*x))
  have qmem := base (Integral.natCast p q.val)
  convert mul_mem (mul_mem (mul_mem gap qmem) (base (integral_ν hne u)))
    (sub_mem (sym (u * (πq q)⁻¹) (v * πq q)) (mul_mem qmem (sym u v))) using 1
  funext i
  rw [ps_eval_ρ, ps_eval_ρ, vf, vg]
  simp only [scale, psChar_apply, localGap_symm (α i) (β i), Pi.mul_apply, Pi.sub_apply]
  rw [map_mul (α i) u, map_mul (β i) u, map_inv (α i), map_inv (β i), map_mul (β i) v, map_mul (α i) v]
  dsimp only [u, v]
  ring

end Jacquet

end OAI.NumberTheory.Transcendence.Modularity.Descent
