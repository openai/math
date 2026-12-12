module

public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Growth
public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Formula
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Unfolding the regulated Rankin--Selberg integral

We insert a height-dependent radial cutoff on primitive terms. Since the
row gcd controls this cutoff in unfolded coordinates, the next step is a
sum of horizontal-strip integrals indexed by that gcd.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

open _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular ModularGroup MeasureTheory Set Filter Topology

/-! ### The horizontal strip -/

def strip : Set ℍ := {z | z.re ∈ Ioc (0 : ℝ) 1}

lemma strip_measurableSet : MeasurableSet strip :=
  measurableSet_Ioc.preimage continuous_re.measurable

lemma strip_xy : xy '' strip = Ioc 0 1 ×ˢ Ioi 0 := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨hz,z.im_pos⟩
  · rintro ⟨hx,hy⟩
    exact ⟨⟨⟨x,y⟩,hy⟩,hx,rfl⟩

abbrev parabolic := Subgroup.zpowers T

lemma strip_fd : IsFundamentalDomain parabolic strip volume := by
  apply IsFundamentalDomain.mk' strip_measurableSet.nullMeasurableSet
  intro z
  have h : ∃! n : ℤ, z.re + n ∈ Ioc (0:ℝ) 1 := by
    simpa using existsUnique_add_zsmul_mem_Ioc (a := (1:ℝ)) one_pos z.re 0
  obtain ⟨n, hn, hu⟩ := h
  refine ⟨⟨T^n,n,rfl⟩, ?_, ?_⟩
  · change (T^n • z).re ∈ Ioc _ _
    rwa [re_T_zpow_smul]
  · rintro ⟨_,k,rfl⟩ hk
    change (T^k • z).re ∈ Ioc _ _ at hk
    rw [re_T_zpow_smul] at hk
    obtain rfl := hu _ hk
    rfl

open Matrix

lemma mem_parabolic_iff (g : SL(2,ℤ)) :
    g ∈ parabolic ↔ g 1 = (1 : SL(2,ℤ)) 1 := by
  constructor
  · rintro ⟨k,rfl⟩
    ext i
    fin_cases i <;> simp [coe_T_zpow]
  · intro h
    have c : g 1 0 = 0 := congrFun h 0
    have d : g 1 1 = 1 := congrFun h 1
    have a : g 0 0 = 1 := by simpa only [det_fin_two,c,d,mul_one,mul_zero,sub_zero] using g.property
    refine ⟨g 0 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a,c,d,coe_T_zpow]

lemma row_mul_eq {g h : SL(2,ℤ)} (he : g 1 = h 1) (k : SL(2,ℤ)) :
    (g*k) 1 = (h*k) 1 := by
  ext i
  simp [mul_apply, he]

lemma mem_parabolic_coset (g h : SL(2,ℤ)) :
    g * h⁻¹ ∈ parabolic ↔ g 1 = h 1 := by
  rw [mem_parabolic_iff]
  exact ⟨fun e => by simpa using row_mul_eq e h,
    fun e => by simpa using row_mul_eq e h⁻¹⟩

lemma parabolic_le (M : ℕ) : parabolic ≤ Gamma1 M := by
  rintro _ ⟨k,rfl⟩
  simp [coe_T_zpow]

/-! ### Fiber decomposition by content -/

variable {M : ℕ}

def content (b : ZMod M) (p : Index) := (row b p 0).gcd (row b p 1)
abbrev Fiber (b : ZMod M) (e : ℕ) := {p : Index // content b p = e}

section Fiber
variable [NeZero M] {b : ZMod M} {e : ℕ}

lemma unit_content (hb : IsUnit b) (p : Index) : IsUnit (content b p : ZMod M) := by
  obtain ⟨k,hk⟩ : (content b p : ℤ) ∣ row b p 1 := Int.gcd_dvd_right ..
  rw [← (residue_row b p).2, hk, Int.cast_mul, Int.cast_natCast] at hb
  exact isUnit_of_mul_isUnit_left hb

omit [NeZero M] in
lemma ker_diamond (a : Gamma0 M) :
    a.val ∈ Gamma1 M ↔ Gamma0Map M a = 1 := by
  rw [Gamma1_mem, ← Gamma1_to_Gamma0_mem]
  rfl

open EisensteinSeries

lemma fiber_lift (he : IsUnit (e : ZMod M)) (hne : e ≠ 0)
    {α : ZMod M} (hα : (e:ZMod M) * α = b)
    (p : Fiber b e) :
    ∃ g : Gamma0 M, Gamma0Map M g = α ∧ row b p = (e:ℤ) • g.val 1 := by
  have : NeZero e := ⟨hne⟩
  obtain ⟨g,-,hg⟩ := bottom_row_surj (show IsCoprime _ _ from
    finGcdMap_div (row b p) p.property)
  have hr : row b p = (e:ℤ) • g 1 := by
    beta_reduce at hg
    rw [hg]
    ext i
    refine (Int.mul_ediv_cancel' ?_).symm
    refine dvd_trans (dvd_of_eq (congrArg (Nat.cast : ℕ → ℤ) p.property.symm)) ?_
    fin_cases i
    · exact Int.gcd_dvd_left _ _
    · exact Int.gcd_dvd_right _ _
  have h := residue_row b p
  rw [hr] at h
  simp only [residue,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast] at h
  refine ⟨⟨g,Gamma0_mem.mpr (he.mul_right_inj.mp (h.1.trans (mul_zero _).symm))⟩,
    he.mul_right_inj.mp (h.2.trans hα.symm), hr⟩

lemma lift_fiber (g : Gamma0 M) (hg : (e:ZMod M) * Gamma0Map M g = b) :
    ∃ p : Fiber b e, row b p = (e:ℤ) • g.val 1 := by
  have : residue b ((e:ℤ) • g.val 1) := by
    simp only [residue,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,
      Gamma0_mem.mp g.property,mul_zero]
    exact ⟨trivial,hg⟩
  obtain ⟨p,hp⟩ := (residue_iff ..).mp this
  refine ⟨⟨p,?_⟩, hp⟩
  change finGcdMap (row b p) = e
  rw [hp, finGcdMap_smul _ (Int.isCoprime_iff_gcd_eq_one.mp (bottom_row_coprime g.val))]
  simp

lemma fiber_tile (F : SiegelDomain (Gamma1 M))
    (hne : e ≠ 0) {α : ZMod M} (hu : IsUnit α) (hα : (e:ZMod M) * α = b)
    (g : Fiber b e → Gamma0 M)
    (hg : ∀ p, Gamma0Map M (g p) = α)
    (hr : ∀ p : Fiber b e, row b p = (e:ℤ) • (g p).val 1)
    (z : ℍ) :
    ∃! q : Fiber b e × parabolic, (g q.1).val⁻¹ • (q.2 • z) ∈ F.carrier := by
  obtain ⟨a,ha⟩ : ∃ a : Gamma0 M, Gamma0Map M a = α := by
    obtain ⟨a,ha,ha'⟩ := diamond_lift α hu
    exact ⟨⟨a,ha⟩,ha'⟩
  refine tile_criterion F (fun p => (g p).val) a.val ?_ ?_ z
  · intro p h hh
    have hm := parabolic_le M hh
    let t : Gamma0 M := ⟨h, Gamma1_in_Gamma0 M hm⟩
    apply (ker_diamond ((g p)⁻¹ * t * a)).mpr
    rw [map_mul,map_mul, (ker_diamond t).mp hm,mul_one,ha, ← hg p, ← map_mul,
      inv_mul_cancel,map_one]
  · intro c hc
    let d : Gamma0 M := ⟨c⁻¹, Gamma1_in_Gamma0 M ((Gamma1 M).inv_mem hc)⟩
    let k := a * d
    have hk : (e:ZMod M) * Gamma0Map M k = b := by
      rw [map_mul,ha,(ker_diamond d).mp ((Gamma1 M).inv_mem hc),mul_one,hα]
    obtain ⟨p,hp⟩ := lift_fiber k hk
    have hm : c * a.val⁻¹ = k.val⁻¹ := by
      change _ = (a.val * c⁻¹)⁻¹
      group
    simp_rw [mul_assoc, hm, mem_parabolic_coset]
    refine ⟨p, ?_, fun p' hp' => Subtype.ext (row_injective b ?_)⟩
    · exact smul_right_injective _ (Int.natCast_ne_zero.mpr hne) ((hr p).symm.trans hp)
    · rw [hr p', hp, hp']

end Fiber

/-! ### The regulated integrand and its estimates -/

variable (m : ℕ) (f : Newform)

/-- The second Eisenstein difference, together with the cusp form and
the Euclidean/hyperbolic conversion factor. -/
def companion (r s : ZMod M) (z : ℍ) :=
  conj (eis m r s z) * f z * (z.im : ℂ)^2

def regulated (δ : ℝ) (b b' r s : ZMod M) (z : ℍ) : ℂ :=
  series (m := m) .pair δ b b' z * companion m f r s z

def envelope (r s : ZMod M) (z : ℂ) : ℝ := ‖eis m r s z‖ * z.im ^ 2

lemma companion_norm (r s : ZMod M) (z : ℍ) :
    ‖companion m f r s z‖ = envelope m r s z * ‖f z‖ := by
  simp [companion,envelope]
  ring

variable {r s : ZMod M} [NeZero M]

open PolyBound

lemma poly_envelope (hr : r ≠ 0) (hs : s ≠ 0) : PolyBound (envelope m r s) :=
  (poly_eis m hr hs).norm.mul (PolyBound.im.pow 2)

lemma companion_cont (hr : r ≠ 0) (hs : s ≠ 0) : Continuous (companion m f r s) :=
  ((continuous_eis m hr hs).star.mul (ModularFormClass.holo f.form).continuous).mul
    ((Complex.continuous_ofReal.comp continuous_im).pow 2)

variable (F : SiegelDomain (Gamma1 M))

lemma damp (hr : r ≠ 0) (hs : s ≠ 0) {c : ℂ → ℝ} (hc : PolyBound c) :
    ∃ B : ℝ, ∀ z ∈ F.carrier, c z * ‖companion m f r s z‖ ≤ B := by
  obtain ⟨B,h⟩ := decay f.form F (hc.mul (poly_envelope m hr hs))
  refine ⟨B,fun z hz => ?_⟩
  rw [companion_norm, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans (h z hz)

lemma limit_regulated {b b' : ZMod M} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    IntegrableOn (regulated m f 0 b b' r s) F.carrier ∧
    Tendsto (fun δ => ∫ z in F.carrier, regulated m f δ b b' r s z)
      (𝓝[>] 0) (𝓝 (∫ z in F.carrier, regulated m f 0 b b' r s z)) := by
  let A := 4 * (M+3)^(2*m+4) * ∑' p, maj b b' p
  obtain ⟨B,hB⟩ := damp m f F hr hs
    ((PolyBound.const A).mul (poly_size.pow (2*(2*m+4))))
  have hc δ (hδ : 0 ≤ δ) : Continuous (regulated m f δ b b' r s) :=
    (continuous_series_pair m hδ hb hb').mul (companion_cont m f hr hs)
  have bd δ (hδ : 0 ≤ δ) : ∀ᵐ z ∂(volume.restrict F.carrier),
      ‖regulated m f δ b b' r s z‖ ≤ B := by
    filter_upwards [ae_restrict_mem F.measurableSet] with z hz
    rw [regulated,norm_mul]
    exact (mul_le_mul_of_nonneg_right (bound_series .pair hδ hb hb' z.im_pos)
      (norm_nonneg _)).trans (hB z hz)
  refine ⟨Integrable.of_bound (hc 0 le_rfl).aestronglyMeasurable B (bd 0 le_rfl), ?_⟩
  have h0 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 ≤ δ :=
    mem_of_superset self_mem_nhdsWithin Ioi_subset_Ici_self
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (h0.mono fun δ hδ => (hc δ hδ).aestronglyMeasurable) (h0.mono bd)
    (integrable_const _) (Eventually.of_forall fun z =>
      (limit_series .pair hb hb' z.im_pos).mul tendsto_const_nhds)

def chunk (δ : ℝ) (b r s : ZMod M) (p : Index) (z : ℍ) : ℂ :=
  piece (m := m) .pair δ b z p * companion m f r s z

variable {δ : ℝ} {b : ZMod M}

lemma chunk_est (hδ : 0 < δ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    (∀ p, IntegrableOn (chunk m f δ b r s p) F.carrier) ∧
    Summable (fun p => ∫ z in F.carrier, ‖chunk m f δ b r s p z‖) := by
  have hscale : PolyBound (fun z => (scale M δ z)⁻¹) := by
    simp only [scale, inv_div]
    simp only [div_eq_mul_inv]
    exact PolyBound.im.mul (PolyBound.const _)
  obtain ⟨B,hB⟩ := damp m f F hr hs
    (((PolyBound.const 1).add hscale).mul ((poly_env M).pow (2*m+4)))
  have bd p : ∀ᵐ z ∂(volume.restrict F.carrier),
      ‖chunk m f δ b r s p z‖ ≤ B * tailW b p ^ 3 := by
    filter_upwards [ae_restrict_mem F.measurableSet] with z hz
    rw [chunk,norm_mul]
    apply (mul_le_mul_of_nonneg_right
      (cutLat_bound .pair (scale_pos M hδ z.im_pos) hb z.im_pos p)
      (norm_nonneg _)).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hB z hz) (pow_nonneg (tail_nonneg ..) _)
  constructor
  · intro p
    exact Integrable.of_bound
      ((continuous_piece_pair m δ hb p).mul
        (companion_cont m f hr hs)).aestronglyMeasurable _ (bd p)
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      (((tail_sum b).mul_left B).mul_left ((volume.restrict F.carrier).real univ))
    intro p
    simpa only [integral_const,smul_eq_mul] using integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _) (bd p)

def chunkInt (δ : ℝ) (b r s : ZMod M) (p : Index) : ℂ :=
  ∫ z in F.carrier, chunk m f δ b r s p z

def fiberInt (δ : ℝ) (b r s : ZMod M) (e : ℕ) : ℂ :=
  ∑' p : Fiber b e, chunkInt m f F δ b r s p

lemma total_fiber {b' : ZMod M} (hδ : 0 < δ) (hb : b ≠ 0) (hb' : b' ≠ 0)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    HasSum (fun e => fiberInt m f F δ b r s e - fiberInt m f F δ b' r s e)
      (∫ z in F.carrier, regulated m f δ b b' r s z) := by
  have aux (t : ZMod M) (ht : t ≠ 0) : ∃ v,
      HasSum (chunkInt m f F δ t r s) v ∧ HasSum (fiberInt m f F δ t r s) v := by
    obtain ⟨hi,h⟩ := chunk_est m f F hδ ht hr hs
    have hh := hasSum_integral_of_summable_integral_norm hi h
    refine ⟨_,hh, ?_⟩
    apply ((Equiv.sigmaFiberEquiv (content t)).hasSum_iff.mpr hh).sigma
    intro e
    exact (hh.summable.subtype _).hasSum
  obtain ⟨v,hv,h⟩ := aux _ hb
  obtain ⟨w,hw,h'⟩ := aux _ hb'
  suffices v - w = (∫ z in F.carrier, regulated m f δ b b' r s z) from
    this ▸ h.sub h'
  apply (hv.sub hw).unique
  obtain ⟨hi,hn⟩ := chunk_est m f F hδ hb hr hs
  obtain ⟨hi',hn'⟩ := chunk_est m f F hδ hb' hr hs
  have he z : regulated m f δ b b' r s z =
      ∑' p, (chunk m f δ b r s p z - chunk m f δ b' r s p z) := by
    simp only [regulated,series,term,chunk,← sub_mul,tsum_mul_right]
  simp_rw [he,chunkInt, ← integral_sub (hi _) (hi' _)]
  apply hasSum_integral_of_summable_integral_norm (fun p => (hi p).sub (hi' p))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hn.add hn')
  intro p
  rw [← integral_add (hi p).norm (hi' p).norm]
  exact integral_mono ((hi p).sub (hi' p)).norm
    ((hi p).norm.add (hi' p).norm) fun _ => norm_sub_le ..

lemma fiber_zero (hb : IsUnit b) {e : ℕ} (he : ¬ IsUnit (e:ZMod M)) :
    fiberInt m f F δ b r s e = 0 := by
  have : IsEmpty (Fiber b e) :=
    ⟨fun p => he (p.property ▸ unit_content hb p)⟩
  exact tsum_empty

/-! ### The integral over one fiber -/

variable {f} (hM : f.level ∣ M)

def chi (hm : f.level ∣ M) : ZMod M →* ℂ where
  toFun x := f.eps (ZMod.castHom hm _ x)
  map_one' := by rw [map_one,map_one]
  map_mul' _ _ := by rw [map_mul,map_mul]

lemma chi_eq (x : ZMod M) : chi hM x = f.eps x.val := by
  change f.eps (ZMod.castHom hM _ x) = _
  rw [ZMod.castHom_apply,ZMod.cast_eq_val]

omit [NeZero M] in
lemma chi_nat (n : ℕ) : chi hM n = f.eps n :=
  congrArg f.eps (map_natCast (ZMod.castHom hM _) _)

lemma companion_slash (g : Gamma0 M) (hr : r ≠ 0) (hs : s ≠ 0) (z : ℍ) :
    companion m f r s (g.val • z) =
      conj (denom g.val z)^m * chi hM (Gamma0Map M g) *
        companion m f (r * Gamma0Map M g) (s * Gamma0Map M g) z := by
  have hg : g.val ∈ Gamma0 f.level := by
    simpa only [Gamma0_mem, map_intCast,map_zero] using
      congrArg (ZMod.castHom hM (ZMod f.level)) (Gamma0_mem.mp g.property)
  have hc : chi hM (Gamma0Map M g) = f.eps (g.val 1 1) :=
    congrArg f.eps (map_intCast (ZMod.castHom hM _) _)
  have hd : denom g.val z ≠ 0 := denom_ne_zero _ _
  have hd' := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hd
  rw [companion, companion, slash_eis g m hr hs, unslash g.val 2 f, f.diamond g.val hg,
    ModularGroup.im_smul_eq_div_normSq, Complex.ofReal_div, ← Complex.mul_conj,
    hc, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, pow_add, zpow_ofNat]
  field_simp

include hM in
lemma companion_parabolic (hr : r ≠ 0) (hs : s ≠ 0) (h : parabolic) (z : ℍ) :
    companion m f r s (h • z) = companion m f r s z ∧ (h • z).im = z.im := by
  have h1 := parabolic_le M h.property
  let g : Gamma0 M := ⟨h, Gamma1_in_Gamma0 M h1⟩
  have hd : denom g.val z = 1 := by
    have he : g.val 1 = _ := (mem_parabolic_iff _).mp h.property
    simp [ModularGroup.denom_apply, he]
  change companion m f r s (g.val • z) = _ ∧ (g.val • z).im = _
  rw [companion_slash m hM g hr hs,(ker_diamond g).mp h1,
    ModularGroup.im_smul_eq_div_normSq, hd]
  simp

def model (f : Newform) (δ : ℝ) (e : ℕ) (K : ℂ) (x y : ZMod M) (z : ℍ) : ℂ :=
  K * (header m M e * ramp m (δ * e^2) z.im) * companion m f x y z

variable [Nontrivial (ZMod M)]

lemma fiber_formula (hδ : 0 < δ) (hb : IsUnit b) (hr : r ≠ 0) (hs : s ≠ 0)
    {e : ℕ} (he : IsUnit (e:ZMod M))
    {x y : ZMod M} (hx : b * x = e * r) (hy : b * y = e * s)
    {K : ℂ} (hK : K * chi hM b = f.eps e) :
    IntegrableOn (model m f δ e K x y) strip ∧
      fiberInt m f F δ b r s e = ∫ z in strip, model m f δ e K x y z := by
  have hne : e ≠ 0 := fun h => he.ne_zero (by rw [h, Nat.cast_zero])
  obtain ⟨α,hα⟩ : ∃ α : ZMod M, (e:ZMod M) * α = b := by
    obtain ⟨α,hα⟩ := he.dvd (a := b)
    exact ⟨α,hα.symm⟩
  have hu : IsUnit α := isUnit_of_mul_isUnit_right (hα.symm ▸ hb)
  have ex : x * α = r := he.mul_right_inj.mp (by rw [mul_comm x,← mul_assoc,hα,hx])
  have ey : y * α = s := he.mul_right_inj.mp (by rw [mul_comm y,← mul_assoc,hα,hy])
  have nx : x ≠ 0 := fun h => hr (by rw [← ex,h,zero_mul])
  have ny : y ≠ 0 := fun h => hs (by rw [← ey,h,zero_mul])
  have ek : K * chi hM α = 1 := by
    apply (he.map (chi hM)).mul_right_inj.mp
    rw [mul_left_comm,← map_mul,hα,hK,mul_one,chi_nat]
  choose g hg hrow using fiber_lift he hne hα
  let A := model m f δ e K x y
  have transform (p : Fiber b e) (z : ℍ) :
      A ((g p).val • z) = chunk m f δ b r s p z := by
    have hd : conj (denom (g p).val z) ≠ 0 := by simp [denom_ne_zero]
    unfold A model chunk
    rw [companion_slash m hM (g p) nx ny, hg p,ex,ey,
      seed_at (r := b) m e _ p.val (fun k => congrFun (hrow p) k)]
    field_simp
    linear_combination piece (m := m) .pair δ b z p * companion m f r s z * ek
  have inv h z : A ((h : parabolic) • z) = A z := by
    obtain ⟨hc,hi⟩ := companion_parabolic m hM nx ny h z
    unfold A model
    rw [hc, hi]
  obtain ⟨hi,hsum⟩ := chunk_est m f F hδ hb.ne_zero hr hs
  have h := unfold_tile parabolic F.measurableSet strip_fd (fun p => (g p).val)
    (fiber_tile F hne hu hα g hg hrow) A inv
  simp only [transform] at h
  obtain ⟨hi',heq⟩ := h (fun p => hi p.val) (hsum.subtype _)
  exact ⟨hi',heq.tsum_eq⟩

omit [Nontrivial (ZMod M)] in
lemma model_diff {x y t : ZMod M} (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0)
    (e : ℕ) (K : ℂ) :
    model m f δ e K x y = fun z =>
      model m f δ e K x t z - model m f δ e K y t z := by
  funext z
  unfold model companion
  rw [← (properties m hx hy).sub ht z.im_pos, map_sub]
  ring

/-! ### Taking the difference -/

structure Good (f : Newform) (q : ℕ) (u a : ZMod M) : Prop where
  level : 2 ≤ f.level
  prime : q.Prime
  modulus : M = f.level * q
  unit : IsUnit u
  unit_a : IsUnit a
  proj : (a.val : ZMod f.level) = 1

def shiftCoeff (f : Newform) (u : ZMod M) (e : ℕ) :=
  (f.eps u.val)⁻¹ * f.eps e

/-- 2i times the fiber difference. -/
def contribution (m : ℕ) (f : Newform) (F : SiegelDomain (Gamma1 M))
    (δ : ℝ) (q : ℕ) (u a : ZMod M) (e : ℕ) :=
  2 * Complex.I *
    (fiberInt m f F δ u (u*a) (u*q) e - fiberInt m f F δ (u*a) (u*a) (u*q) e)

variable {q : ℕ} {u a : ZMod M}

namespace Good

variable (h : Good f q u a)

include h

section
omit [NeZero M] [Nontrivial (ZMod M)]

lemma q_ne : (q : ZMod M) ≠ 0 := by
  have hlt : q < M := h.modulus.symm ▸ lt_mul_of_one_lt_left h.prime.pos h.level
  intro he
  exact (Nat.not_dvd_of_pos_of_lt h.prime.pos hlt) ((ZMod.natCast_eq_zero_iff ..).mp he)

lemma ua : IsUnit (u*a) := h.unit.mul h.unit_a

lemma uq : u*q ≠ 0 :=
  fun he => h.q_ne (h.unit.mul_right_inj.mp (he.trans (mul_zero _).symm))

lemma dvd : f.level ∣ M := h.modulus.symm ▸ dvd_mul_right ..

end

omit [Nontrivial (ZMod M)] in
lemma aq : a*q = q := by
  have hd : (f.level : ℤ) ∣ (a.val : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_one,h.proj,sub_self]
  have : (M : ℤ) ∣ ((a.val : ℤ) - 1) * q := by
    rw [show (M:ℤ) = f.level * (q:ℤ) by exact_mod_cast h.modulus]
    exact mul_dvd_mul hd dvd_rfl
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  push_cast at this
  simpa [sub_mul, sub_eq_zero] using this

omit [Nontrivial (ZMod M)] in
lemma bad {e : ℕ} (he : ¬ IsUnit (e : ZMod M)) : f.eps e = 0 ∨ a * e = e := by
  by_cases hd : IsUnit (e : ZMod f.level)
  · right
    have : q ∣ e := by
      by_contra hn
      apply he
      rw [ZMod.isUnit_iff_coprime, h.modulus]
      exact ((ZMod.isUnit_iff_coprime ..).mp hd).mul_right
        (h.prime.coprime_iff_not_dvd.mpr hn).symm
    obtain ⟨k,rfl⟩ := this
    rw [Nat.cast_mul,← mul_assoc,h.aq]
  · exact .inl (MulChar.map_nonunit _ hd)

omit [Nontrivial (ZMod M)] in
lemma contrib_bad {e : ℕ} (he : ¬ IsUnit (e : ZMod M)) :
    contribution m f F δ q u a e = 0 := by
  rw [contribution,fiber_zero m f F h.unit he,fiber_zero m f F h.ua he, sub_zero, mul_zero]

lemma contrib (hδ : 0 < δ) {e : ℕ} (he : IsUnit (e : ZMod M)) :
    IntegrableOn (model m f δ e (shiftCoeff f u e) (a*e : ZMod M) e) strip ∧
    contribution m f F δ q u a e =
      2 * Complex.I * ∫ z in strip, model m f δ e (shiftCoeff f u e) (a*e : ZMod M) e z := by
  have hK : shiftCoeff f u e * chi h.dvd u = f.eps e := by
    rw [shiftCoeff, ← chi_eq h.dvd, mul_right_comm,
      inv_mul_cancel₀ (h.unit.map (chi h.dvd)).ne_zero, one_mul]
  have hK' : shiftCoeff f u e * chi h.dvd (u*a) = f.eps e := by
    rw [map_mul, chi_eq h.dvd a, h.proj,map_one,mul_one,hK]
  obtain ⟨i,j⟩ := fiber_formula m F h.dvd hδ h.unit h.ua.ne_zero h.uq he
    (x := a*e) (y := (e:ZMod M)*q) (by ring) (by ring) hK
  have hy : u*a*((e:ZMod M)*q) = e*(u*q) := by rw [mul_comm (e:ZMod M), ← mul_assoc,
    mul_assoc u a, h.aq, mul_comm]
  obtain ⟨i',j'⟩ := fiber_formula m F h.dvd hδ h.ua h.ua.ne_zero h.uq he
    (x := e) (by ring) hy hK'
  have hn : (e:ZMod M)*q ≠ 0 :=
    fun hz => h.q_ne (he.mul_right_inj.mp (hz.trans (mul_zero _).symm))
  rw [model_diff m (h.unit_a.mul he).ne_zero he.ne_zero hn]
  refine ⟨i.sub i', ?_⟩
  rw [integral_sub i i',contribution,j,j']

lemma sum_contribution (hδ : 0 < δ) :
    HasSum (contribution m f F δ q u a)
      (2 * Complex.I * ∫ z in F.carrier, regulated m f δ u (u*a) (u*a) (u*q) z) :=
  (total_fiber m f F hδ h.unit.ne_zero h.ua.ne_zero h.ua.ne_zero h.uq).mul_left _

theorem limit_unfold :
    IntegrableOn (integrand m f q u a) F.carrier ∧
    Tendsto (fun δ => ∑' e, contribution m f F δ q u a e) (𝓝[>] 0)
      (𝓝 (2 * Complex.I * ∫ z in F.carrier, integrand m f q u a z)) := by
  have he : integrand m f q u a = regulated m f 0 u (u*a) (u*a) (u*q) := by
    funext z
    rw [integrand,contracted_eq m h.unit.ne_zero h.ua.ne_zero z.im_pos,regulated,companion]
    ring
  obtain ⟨hi,ht⟩ := limit_regulated m f F h.unit.ne_zero h.ua.ne_zero h.ua.ne_zero h.uq
  rw [he]
  refine ⟨hi,(ht.const_mul _).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (sum_contribution m F h hδ).tsum_eq.symm

end Good

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
