module
public import OAI.NumberTheory.RankCircuits.XL.North.Chill
public import OAI.NumberTheory.RankCircuits.XL.Seed.NFBridge
import OAI.NumberTheory.RankCircuits.XL.Seed.Approx

/-! Place label attached to an embedding; norm characterization. -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Neck
open Function Filter Topology

variable (p : Nat.Primes)
open Seed NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

lemma ord_p (v : V K) : v.ord (v.p : ℕ) = v.e := by
  have he : (v.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 K)) =
      Ideal.span {((v.p : ℕ) : 𝓞 K)} := by
    rw [v.under_eq, Ideal.map_span, Set.image_singleton, map_natCast]
  have hi : Ideal.span {((v.p : ℕ) : 𝓞 K)} ≠ ⊥ := by simp [v.p.2.ne_zero]
  rw [v.ord_count (Nat.cast_ne_zero.mpr v.p.2.ne_zero), V.e,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ) v.asIdeal
      (by rwa [he]), he,
    ← map_natCast (algebraMap (𝓞 K) K), ← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v hi]
  have h := congrArg Ideal.absNorm (v.maxPowDividing_eq_pow_multiplicity hi)
  rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, map_pow, map_pow] at h
  exact congrArg _ ((pow_right_strictMono₀ v.one_lt_q).injective h)

abbrev here (a : Emb K) : K →+* QL p := (via p).comp a.hom

section
omit [NumberField K]

lemma bound_here (a : Emb K) (x : 𝓞 K) : ‖here p a x‖ ≤ 1 :=
  (integral_iff p _).mp (IsIntegral.tower_top
    ((isIntegral_algHom_iff (here p a).toIntAlgHom (here p a).injective).mpr x.2))

def spot (a : Emb K) : 𝓞 K →+* kL p :=
  (red p).comp (OL.restrict p ((here p a).comp (algebraMap _ K)) (bound_here p a))

lemma spot_eq (a : Emb K) (x : 𝓞 K) : spot p a x = small p (here p a x) := by
  unfold spot
  rw [RingHom.comp_apply, ← small_coe, OL.coe_restrict]; rfl

lemma here_smul (a : Emb K) (g : GLoc p) (x : K) :
    here p (loc p g • a) x = g (here p a x) := via_loc p g _

lemma spot_smul (a : Emb K) (g : GLoc p) (x : 𝓞 K) :
    spot p (loc p g • a) x = air p g (spot p a x) := by
  rw [spot_eq, spot_eq, here_smul, air_small]

end

omit [NumberField K] in
private lemma p_mem (a : Emb K) : ((p : ℕ) : 𝓞 K) ∈ RingHom.ker (spot p a) := by
  rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

def label (a : Emb K) : V K :=
  ⟨RingHom.ker (spot p a), RingHom.ker_isPrime _, by
    intro h
    have := p_mem p a
    rw [h, Ideal.mem_bot] at this
    exact Nat.cast_ne_zero.mpr p.2.ne_zero this⟩

lemma label_ideal (a : Emb K) : (label p a).asIdeal = RingHom.ker (spot p a) := by rfl

lemma label_smul (a : Emb K) (g : GLoc p) : label p (loc p g • a) = label p a := by
  ext x
  rw [label_ideal, label_ideal, RingHom.mem_ker, RingHom.mem_ker, spot_smul, map_eq_zero]

lemma prime_label (a : Emb K) : (label p a).p = p :=
  Subtype.ext (((Nat.dvd_prime p.2).mp (((label p a).mem_asIdeal_natCast _).mp
    (p_mem p a))).resolve_left (label p a).p.2.ne_one)

lemma unit_integral (a : Emb K) {x : K} (hx : x ≠ 0)
    (hi : 0 ≤ divisor x) (h : divisor x (label p a) = 0) : ‖here p a x‖ = 1 := by
  obtain ⟨z,rfl⟩ := lat_zero.mp ((lat_iff hx).mpr hi)
  rw [← small_ne_zero, ← spot_eq, Ne, ← RingHom.mem_ker, ← label_ideal, V.mem_iff _ hx]
  exact not_lt.mpr h.le

lemma unit (a : Emb K) {x : K} (hx : x ≠ 0) (h : (label p a).ord x = 0) :
    ‖here p a x‖ = 1 := by
  change divisor x (label p a) = 0 at h
  obtain ⟨y,hy,e⟩ := hit (0 ⊔ -divisor x) {label p a}
  have e0 : divisor (y : K) (label p a) = 0 := by
    simp [e _ (Finset.mem_singleton_self _), h]

  have wy := unit_integral p a y.ne_zero (le_sup_left.trans hy) e0
  have wx : ‖here p a (x*y)‖ = 1 := by
    apply unit_integral p a (mul_ne_zero hx y.ne_zero) <;> rw [divisor_mul hx y.ne_zero]
    · exact neg_le_iff_add_nonneg'.mp (le_sup_right.trans hy)
    · simp [e0, h]
  rwa [map_mul, norm_mul, wy, mul_one] at wx

theorem norm_pow_p (a : Emb K) {x : K} (hx : x ≠ 0) :
    ‖here p a x‖ ^ (label p a).e =
      ‖((p : ℕ) : QL p)‖ ^ (label p a).ord x := by
  let v := label p a
  have he : divisor ((p : ℕ) : K) v = v.e := by
    have := ord_p (label p a)
    rw [prime_label] at this
    exact this
  have h₁ := pow_ne_zero v.e hx
  have h₂ := zpow_ne_zero (v.ord x) (show ((p : ℕ) : K) ≠ 0 from Nat.cast_ne_zero.mpr p.2.ne_zero)
  have u := unit p a (div_ne_zero h₁ h₂) (by
    change divisor _ v = 0
    rw [divisor_div h₁ h₂, divisor_pow, divisor_zpow]
    simp [he, V.ord, mul_comm])
  rw [map_div₀, map_pow, map_zpow₀, map_natCast, norm_div, norm_pow, norm_zpow] at u
  exact (div_eq_one_iff_eq (zpow_ne_zero _ (norm_p_pos p).ne')).mp u
