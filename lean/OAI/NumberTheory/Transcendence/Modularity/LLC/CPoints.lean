module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelCore
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CAdCalc
public import OAI.NumberTheory.Transcendence.Modularity.EC.Short
public import OAI.NumberTheory.Transcendence.Geo.An.Separated
import Mathlib.Algebra.AlgebraicCard
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.HPlot
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Modularity.LLC.CMoveExtension

/-!
# Uniformization of the interior

A parametrization of the interior points (as a set) of the model curve,
using Weierstrass uniformization plus strong approximation.

Column convention, with the vector `(u,v)` corresponding to the period
`τ v - u`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization

open UpperHalfPlane MixedTate.Elliptic
open scoped Matrix MatrixGroups

/-! ## Homotheties -/

def period (τ : ℍ) (v : Fin 2 → ℤ) : ℂ :=
  (τ : ℂ) * v 1 - v 0

variable {τ σ : ℍ} {m n : Lvl}

lemma period_mem (τ : ℍ) (v) : period τ v ∈ lat τ :=
  mem_lat.mpr ⟨v 1,-v 0,by simp [period,mul_comm]; ring⟩

lemma period_exists {z : ℂ} (h : z ∈ lat τ) : ∃ v, period τ v = z := by
  obtain ⟨b,a,rfl⟩ := mem_lat.mp h
  exact ⟨![-a,b], by simp [period,mul_comm]⟩

def factor (γ : GLQr) (τ : ℍ) : ℂ :=
  (γ.val.det.val : ℂ) / denom (GLQr.real γ) τ
variable {γ : GLQr} {A : Matrix (Fin 2) (Fin 2) ℤ}

lemma factor_mul (h : Realizes γ A) (τ : ℍ) (v) :
    factor γ τ * period τ v = period (GLQr.real γ • τ) (A *ᵥ v) := by
  rw [period, period, coe_smul_of_det_pos (GLQr.real_pos γ), factor, ← h.det]
  have := denom_ne_zero (GLQr.real γ) τ
  field_simp
  simp [num,denom,h.entry,Matrix.det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

lemma real_sl (a : SL(2,ℤ)) (τ : ℍ) :
    GLQr.real (GLQr.sl a) • τ = a • τ := by
  rw [GLQr.real_sl]
  rfl

lemma factor_sl (a : SL(2,ℤ)) (τ : ℍ) :
    factor (GLQr.sl a) τ = (denom a τ)⁻¹ := by
  rw [factor, ← (Realizes.sl a).det, a.property, GLQr.real_sl]
  simp
  rfl

lemma factor_scale (a : SL(2,ℤ)) (τ : ℍ) :
    LatticeScale (stdPair τ) (stdPair (a • τ)) (factor (GLQr.sl a) τ) := by
  rw [factor_sl]
  exact (std_scale a τ).inv

def red (m : Lvl) := GLAd.red m.val

def slRed (m : Lvl) (a : SL(2,ℤ)) : GLMark m :=
  red m (GLQr.adSl a)

lemma slRed_col (a : SL(2,ℤ)) (m v) :
    (slRed m a).val *ᵥ EC.colMod m.val v = EC.colMod m.val (a.val *ᵥ v) := by
  funext i
  simp [slRed,red,EC.colMod,Matrix.mulVec,dotProduct, GLQr.red_adSl_entry]
  fin_cases i <;> simp

lemma level_col (τ : ℍ) (m : Lvl) (v) :
    EC.shortLevel τ m.val (EC.colMod m.val v) = EC.unif τ (period τ v / m.val) :=
  EC.shortLevel_colMod ..

lemma iso_sends (e : (EC.Short τ).Iso (EC.Short σ)) (a : SL(2,ℤ)) (ha : a • τ = σ)
    (h : ∀ z, e.pt (EC.unif τ z) = EC.unif σ (factor (GLQr.sl a) τ * z)) (m : Lvl) (x) :
    e.pt (EC.shortLevel τ m.val x) = EC.shortLevel σ m.val ((slRed m a).val *ᵥ x) := by
  obtain ⟨v,rfl⟩ := EC.colMod_surj _ x
  rw [slRed_col, level_col, level_col]
  rw [h, ← mul_div_assoc, factor_mul (Realizes.sl a), real_sl, ha]

/-! ## Markings -/

def baseMark (m : Lvl) (τ : ℍ) : Mark m ℂ :=
  ⟨EC.Short τ, EC.shortLevel τ m⟩

def marking {m : Lvl} (g : GLMark m) (τ : ℍ) : Mark m ℂ :=
  (baseMark m τ).change g

lemma marking_mark (g : GLMark m) (τ : ℍ) (x) :
    (marking g τ).mark x = EC.shortLevel τ m (g.val *ᵥ x) := rfl

lemma baseMark_onto (m : Lvl) (τ) : (baseMark m τ).Onto :=
  EC.shortLevel_surj τ m

lemma marking_onto (g : GLMark m) (τ) : (marking g τ).Onto :=
  (baseMark_onto m τ).change g

lemma marking_iso (g h : GLMark m) :
    Nonempty ((marking g τ).Iso (marking h σ)) ↔
      ∃ a : SL(2,ℤ), σ = a • τ ∧ h = slRed m a * g := by
  constructor
  · rintro ⟨e⟩
    let f : (EC.Short τ).Iso (EC.Short σ) := e.iso
    obtain ⟨a,hσ,ha⟩ := f.scale.inv.modular
    have u (z) : f.pt (EC.unif τ z) = EC.unif σ (factor (GLQr.sl a) τ * z) := by
      rw [f.pt_unif, factor_sl, ha, inv_inv]
    refine ⟨a,hσ.symm, Units.ext (Matrix.ext_of_mulVec_single ?_)⟩
    intro i
    apply EC.shortLevel_injective σ m
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← iso_sends f a hσ u]
    exact (e.pt_mark _).symm
  · rintro ⟨a,rfl,rfl⟩
    refine ⟨⟨EC.shortIso (factor_scale a τ), ?_⟩⟩
    intro x
    have h' := iso_sends _ a rfl (EC.shortIso_pt (factor_scale a τ)) m (g.val *ᵥ x)
    rw [Matrix.mulVec_mulVec] at h'
    exact h'

lemma marking_change (g h : GLMark m) (τ) :
    (marking g τ).change h = marking (g*h) τ :=
  Mark.change_change ..

lemma baseMark_restrict (h : m.val ∣ n.val) (τ) :
    (baseMark n τ).restrict h = baseMark m τ := by
  refine Mark.ext rfl ?_
  intro x
  obtain ⟨v,rfl⟩ := EC.colMod_surj _ x
  have e : Vec.reduce h (EC.colMod n v) = EC.colMod m v :=
    funext fun _ => (map_intCast (ZMod.castHom h (ZMod m)) _)
  nth_rw 1 [← e]
  rw [Mark.restrict_mark_reduce]
  change EC.Pt.val ((n.val / m.val) • EC.shortLevel τ n (EC.colMod n v)) =
    (EC.shortLevel τ m (EC.colMod m v)).val
  rw [level_col, level_col, ← map_nsmul]
  congr 2
  rw [nsmul_eq_mul, Nat.cast_div h (NeZero.ne _)]
  field_simp [NeZero.ne (n.val:ℂ)]

lemma marking_restrict (h : m ≤ n) (g : GLAd.K) (τ) :
    (marking (red n g) τ).restrict (show m.val ∣ n.val from h) = marking (red m g) τ := by
  rw [marking, Mark.restrict_change, baseMark_restrict]
  exact congrArg _ (IntegralMove.red_red h g)

/-! ## Orbit relation

Useful isolated later for Betti calculations as well, as are the
compatibility lemmas below.
-/

def Rel (m : Lvl) (g : GLAd) (τ : ℍ) (h : GLAd) (σ : ℍ) : Prop :=
  ∃ a : GLQr, σ = GLQr.real a • τ ∧ ∃ k ∈ K m, h = GLQr.ad a * g * k

namespace Rel

variable {g h : GLAd}

lemma ad (m g τ) (a : GLQr) : Rel m g τ (GLQr.ad a * g) (GLQr.real a • τ) :=
  ⟨a,rfl,1,one_mem _,by rw [mul_one]⟩

lemma right (g τ) {k} (hk : k ∈ K m) : Rel m g τ (g*k) τ :=
  ⟨1,by simp,k,hk,by simp⟩

lemma refl (m g τ) : Rel m g τ g τ := by simpa using ad m g τ 1

lemma symm (r : Rel m g τ h σ) : Rel m h σ g τ := by
  obtain ⟨a,rfl,k,hk,rfl⟩ := r
  exact ⟨a⁻¹,by simp,k⁻¹,inv_mem hk,by simp [mul_assoc]⟩

lemma trans {l ρ} (r : Rel m g τ h σ) (s : Rel m h σ l ρ) : Rel m g τ l ρ := by
  obtain ⟨a,rfl,k,hk,rfl⟩ := r
  obtain ⟨b,rfl,t,ht,rfl⟩ := s
  exact ⟨b*a,by simp [mul_smul],k*t,mul_mem hk ht,by simp [mul_assoc]⟩

lemma exists_int (m g τ) : ∃ h : GLAd.K, ∃ σ, Rel m g τ h.val σ := by
  obtain ⟨a,h,rfl⟩ := ad_decomp g
  exact ⟨h,GLQr.real (a⁻¹) • τ, by simpa using ad m (GLQr.ad a * h.val) τ a⁻¹⟩

lemma move {x} (r : Rel n g τ h σ) (d : Dom m n x) :
    Rel m (g*x) τ (h*x) σ := by
  obtain ⟨a,rfl,k,hk,rfl⟩ := r
  exact ⟨a,rfl,_,d.2 k hk, by simp [mul_assoc]⟩

lemma at_red (m : Lvl) (g h : GLAd.K) :
    (∃ k ∈ K m, h.val = g.val * k) ↔ red m h = red m g := by
  have e : (g⁻¹ * h).val ∈ K m ↔ red m h = red m g :=
    (GLAd.mem_Kp_red _ (g⁻¹ * h)).trans (by rw [map_mul,map_inv,inv_mul_eq_one]; exact eq_comm)
  rw [← e, Subgroup.coe_mul,Subgroup.coe_inv]
  exact ⟨by rintro ⟨k,hk,r⟩; simpa [r], fun h => ⟨_,h,by simp⟩⟩

lemma toSl (g h : GLAd.K) {a : GLQr} (r : ∃ k ∈ K m, h.val = GLQr.ad a * g.val * k) :
    ∃ b, GLQr.sl b = a := by
  obtain ⟨k,hk,e⟩ := r
  apply (GLQr.ad_mem_K a).mp
  simpa [e] using mul_mem (mul_mem h.property (inv_mem (GLAd.Kp_le _ hk))) (inv_mem g.property)

lemma int_iff (g h : GLAd.K) :
    Rel m g.val τ h.val σ ↔
      ∃ a : SL(2,ℤ), σ = a • τ ∧ red m h = slRed m a * red m g := by
  simp_rw [slRed, ← map_mul, ← at_red, Subgroup.coe_mul, GLQr.val_adSl, ← real_sl]
  constructor
  · rintro ⟨a,e,r⟩
    obtain ⟨b,rfl⟩ := toSl g h r
    exact ⟨b,e,r⟩
  · rintro ⟨b,e,r⟩
    exact ⟨_,e,r⟩

open CongruenceSubgroup

lemma red_sl (m : Lvl) (a : SL(2,ℤ)) :
    slRed m a = 1 ↔ a ∈ Gamma m.val :=
  (GLAd.mem_Kp_red _ (GLQr.adSl a)).symm.trans (by rw [GLQr.val_adSl, GLQr.ad_sl_mem_Kp])

lemma int_self (g : GLAd.K) :
    Rel m g.val τ g.val σ ↔ ∃ a ∈ Gamma m.val, a • τ = σ := by
  rw [int_iff]
  exact exists_congr fun a => by rw [eq_comm, and_comm, eq_comm (a := red m g), mul_eq_right, red_sl]

end Rel

/-! ## Points -/

lemma marking_iso_iff (g h : GLAd.K) :
    Nonempty ((marking (red m g) τ).Iso (marking (red m h) σ)) ↔
      Rel m g.val τ h.val σ := by rw [marking_iso,Rel.int_iff]

variable [Model] {g h : GLAd}

lemma point_exists (m : Lvl) (g τ) :
    ∃ x : (X m).pt ℂ, ∀ (h : GLAd.K) σ, Models x (marking (red m h) σ) ↔ Rel m g τ h.val σ := by
  obtain ⟨k,ρ,r⟩ := Rel.exists_int m g τ
  obtain ⟨x,hx⟩ := Models.of_onto (Lvl.good_rat m ℂ) (marking_onto (red m k) ρ)
  refine ⟨x,fun h σ => ⟨fun hx' => r.trans ((marking_iso_iff ..).mp ⟨hx.toIso hx'⟩),
    fun s => ((marking_iso_iff k h).mpr (r.symm.trans s)).elim hx.iso⟩⟩

/-- Parametrization of the interior. -/
def point (m : Lvl) (g : GLAd) (τ : ℍ) : (X m).pt ℂ :=
  (point_exists m g τ).choose

lemma point_spec (h : GLAd.K) :
    Models (point m g τ) (marking (red m h) σ) ↔ Rel m g τ h.val σ :=
  (point_exists m g τ).choose_spec h σ

lemma point_models (m) (g : GLAd.K) (τ) :
    Models (point m g.val τ) (marking (red m g) τ) :=
  (point_spec g).mpr (.refl ..)

lemma point_eq :
    point m g τ = point m h σ ↔ Rel m g τ h σ := by
  obtain ⟨k,ρ,r⟩ := Rel.exists_int m g τ
  have e := (point_spec k).mpr r
  exact ⟨fun p => r.trans ((point_spec k).mp (p ▸ e)).symm,
    fun s => e.unique ((point_spec k).mpr (s.symm.trans r))⟩

lemma point_ad (m g τ) (a : GLQr) :
    point m (GLQr.ad a * g) (GLQr.real a • τ) = point m g τ :=
  (point_eq.mpr (.ad m g τ a)).symm

lemma point_right (g τ) {k} (hk : k ∈ K m) :
    point m (g*k) τ = point m g τ :=
  (point_eq.mpr (.right g τ hk)).symm

lemma point_move {x} (d : Dom m n x) (e : point n g τ = point n h σ) :
    point m (g*x) τ = point m (h*x) σ :=
  point_eq.mpr ((point_eq.mp e).move d)

lemma point_j (m) (g : GLAd.K) (τ) :
    (jm m).pt (point m g.val τ) = POne.fin (j τ) :=
  ((point_models m g τ).jm_pt).trans (congrArg POne.fin (EC.short_j τ))

lemma point_interior (m g τ) : (point m g τ).support ∈ Y m :=
  let ⟨k,_,r⟩ := Rel.exists_int m g τ
  ((point_spec k).mpr r).interior

lemma point_generic (m) (g : GLAd.K) (τ) :
    IsMax (point m g.val τ).support ↔ Transcendental ℤ (j τ) := by
  rw [← EC.short_j]
  exact (point_models m g τ).generic.symm

lemma point_deck (d : m ≤ n) (k : GLAd.K) (g τ) :
    (deck d (red m k)).pt (point n g τ) = point m (g*k.val) τ := by
  obtain ⟨a,h,rfl⟩ := ad_decomp g
  obtain ⟨σ,rfl⟩ := MulAction.surjective (GLQr.real a) τ
  rw [point_ad, mul_assoc, point_ad]
  have hx := (point_models n h σ).deck d (red m k) (Lvl.good_rat m ℂ)
  rw [marking_restrict d, marking_change, ← map_mul] at hx
  exact hx.unique (point_models m (h*k) σ)

lemma point_surj {x : (X m).pt ℂ} (hx : x.support ∈ Y m) :
    ∃ g : GLAd.K, ∃ τ, point m g.val τ = x := by
  obtain ⟨α,hα⟩ := Models.exists_of_interior (Lvl.good_rat m ℂ) hx
  obtain ⟨τ,⟨e⟩⟩ := EC.exists_short α.E
  obtain ⟨a,⟨i⟩⟩ := (baseMark_onto m τ).exists_iso_change hα.onto e
  obtain ⟨g,rfl⟩ := GLAd.surjective_red m a
  exact ⟨g,τ,((point_models m g τ).iso i).unique hα⟩

/-! ## Holomorphy

Lift to the ring of holomorphic functions using criterion on
nonzero level columns.
-/

open Analytic AlgebraicGeometry WeierstrassCurve

namespace Family
omit [Model]

def H : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | ∀ z, HolAt f z}
  algebraMap_mem' := fun _ _ => regAt_const
  add_mem' := fun a b z => (a z).add (b z)
  mul_mem' := fun a b z => (a z).mul (b z)

def ev (τ : ℍ) : H →+* ℂ := (Pi.evalRingHom _ τ).comp H.val.toRingHom

lemma ext {x y : H} (h : ∀ τ, ev τ x = ev τ y) : x = y := Subtype.ext (funext h)

lemma unit (x : H) (h : ∀ τ, ev τ x ≠ 0) : IsUnit x :=
  .of_mul_eq_one ⟨x.val⁻¹,fun τ => (x.property τ).inv (h τ)⟩
    (ext fun τ => mul_inv_cancel₀ (h τ))

lemma dense : DenseRange (fun τ => (Sp.pt (ev τ)).support) := by
  rw [DenseRange,dense_iff_closure_eq]
  let t : Set (PrimeSpectrum H) := Set.range fun τ => (Sp.pt (ev τ)).support
  have : PrimeSpectrum.vanishingIdeal t = ⊥ := by
    apply bot_unique
    intro x hx
    apply (Ideal.mem_bot).mpr
    apply ext; intro τ
    rw [map_zero]
    have : ev τ x ∈ IsLocalRing.maximalIdeal ℂ :=
      (PrimeSpectrum.mem_vanishingIdeal ..).mp hx _ ⟨τ,rfl⟩
    rwa [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot] at this
  change closure t = Set.univ
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,this,PrimeSpectrum.zeroLocus_bot]

lemma ext_pt {E : EC H} {P Q : E.Pt} (h : ∀ τ, P.map (ev τ) = Q.map (ev τ)) : P = Q := by
  have : _root_.IsReduced H := ⟨fun x h => ext fun τ => by rw [map_zero]; exact (h.map (ev τ)).eq_zero⟩
  exact EC.Pt.ext (Scheme.pt.ext (Scheme.Hom.ext_geom_dense
    (CategoryTheory.Limits.terminal.from _) (by simp) _ dense
      (fun τ => congrArg EC.Pt.val (h τ))))

def W : WeierstrassCurve H :=
  ⟨0,0,0,⟨_,mdiff_iff_holAt.mp EC.short_hol₄⟩,⟨_,mdiff_iff_holAt.mp EC.short_hol₆⟩⟩

def E : EC H :=
  @EC.mk _ _ W ⟨unit W.Δ fun τ => by rw [← map_Δ]; exact (EC.Short τ).isUnit_Δ.ne_zero⟩

lemma eval (τ) : E.map (ev τ) = EC.Short τ := rfl

lemma exists_pt (v : Vec m.val) :
    ∃ P : E.Pt, (∀ τ, P.map (ev τ) = EC.shortLevel τ m v) ∧ (v ≠ 0 → P.IsAff) := by
  obtain rfl|hv := eq_or_ne v 0
  · exact ⟨0,fun τ => by rw [map_zero, EC.Pt.map_zero]; rfl, by simp⟩
  have hp (τ) : (EC.shortLevel τ m v).IsAff :=
    EC.Pt.isAff_iff.mpr ((map_ne_zero_iff _ (EC.shortLevel_injective ..)).mpr hv)
  have h := EC.shortLevel_hol _ _ hv
  let x : H := ⟨_,mdiff_iff_holAt.mp h.1⟩
  let y : H := ⟨_,mdiff_iff_holAt.mp h.2⟩
  have he : E.toAffine.Equation x y := by
    rw [Affine.equation_iff]
    apply ext; intro τ
    simp only [map_add,map_mul,map_pow]
    exact (hp τ).equation
  refine ⟨E.aff x y he,fun τ => ?_, fun _ => EC.isAff_aff ..⟩
  have hx := E.isAff_aff x y he
  exact (hx.map _).ext (hp τ) (by rw [hx.x_map, EC.x_aff]; rfl) (by rw [hx.y_map, EC.y_aff]; rfl)

lemma exists_mark (m : Lvl) :
    ∃ α : Mark m H, α.Full ∧ ∀ τ, α.map (ev τ) = baseMark m τ := by
  choose f hf ha using exists_pt (m := m)
  let g : Vec m →+ E.Pt :=
    { toFun := f
      map_zero' := ext_pt fun τ => by rw [hf,map_zero,EC.Pt.map_zero]; rfl
      map_add' := fun _ _ => ext_pt fun τ => by rw [hf,map_add,EC.Pt.map_add,hf,hf]; rfl }
  exact ⟨⟨E,g⟩,ha,fun τ => Mark.ext (eval τ) (fun v => congrArg EC.Pt.val (hf v τ))⟩

end Family

open Family in
lemma hol_point_int (m) (g : GLAd.K) (τ) : HolAt (point m g.val) τ := by
  obtain ⟨α,hf,hα⟩ := exists_mark m
  obtain ⟨x,hx⟩ := Models.of_full_rat (hf.change (red m g))
  have h : HolAt (fun σ => Sp.pt (ev σ)) τ :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (.of_forall fun σ f => f.property σ))
  refine ((x.hom.regAt_pt _).comp h).congr (.of_forall fun σ => ?_)
  have h' := hx.map (ev σ)
  rw [Mark.map_change,hα] at h'
  exact h'.unique (point_models m g σ)

lemma point_reduce (m) (a : GLQr) (g : GLAd) (τ) :
    point m (GLQr.ad a * g) τ = point m g (GLQr.real (a⁻¹) • τ) := by
  simpa using point_ad m g (GLQr.real (a⁻¹) • τ) a

lemma hol_point (m g τ) : HolAt (point m g) τ := by
  obtain ⟨a,h,rfl⟩ := ad_decomp g
  exact ((hol_point_int m h _).comp (regAt_smul_GL (GLQr.real_pos a⁻¹) τ)).congr
    (.of_forall fun _ => (point_reduce ..).symm)

lemma continuous_point (m g) : Continuous (point m g) :=
  continuous_iff_continuousAt.mpr fun τ => (hol_point _ _ τ).continuousAt

lemma dense_point_generic (m) (g : GLAd.K) :
    Dense {τ | IsMax (point m g.val τ).support} := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2,ℤ) := Subtype.val_injective.countable
  have hc : (⋃ x ∈ {x : ℂ | IsAlgebraic ℤ x}, {τ | j τ = x}).Countable := by
    apply (Algebraic.countable ..).biUnion
    rintro x -
    obtain ⟨σ,rfl⟩ := surj_j x
    exact (Set.countable_range (fun a : SL(2,ℤ) => a • σ)).mono
      (fun _ e => j_eq_iff.mp (Eq.symm e))
  refine (((hc.image (fun τ => (τ : ℂ))).dense_compl ℂ).preimage
    isOpenEmbedding_coe.isOpenMap).mono (fun τ ht => (point_generic ..).mpr ?_)
  exact fun he => ht ⟨τ,Set.mem_biUnion he rfl,rfl⟩

/-! ## Volume -/

/-- The root of unity corresponding to the identity component.
Its precise normalization won't be needed. -/
def anchor (m : Lvl) : Vol m ℂ :=
  vol (point m 1 I)

def phaseIndex (m : Lvl) : Vol m ℂ ≃ (ZMod m)ˣ :=
  (Equiv.ofBijective _ (anchor m).bijective_smul).symm

def phase (m : Lvl) (x : (X m).pt ℂ) : (ZMod m)ˣ := phaseIndex m (vol x)

lemma phase_eq (x : (X m).pt ℂ) (u) :
    phase m x = u ↔ vol x = u • anchor m :=
  (phaseIndex m).eq_symm_apply.symm

lemma continuous_phase (m : Lvl) : Continuous (phase m) := by
  have : Finite ((Sp (Cyclo m)).pt ℂ) := Finite.of_injective _ Vol.ofPt_injective
  exact (continuous_of_discreteTopology (f := phaseIndex m ∘ Vol.ofPt)).comp
    (volume m).continuous_pt

lemma reduce_anchor (d : m.val ∣ n.val) : (anchor n).reduce d = anchor m := by
  have := vol_deck (show m ≤ n from d) (red m 1) (point n 1 I)
  rw [point_deck] at this
  simpa [anchor] using this.symm

lemma vol_point (m g τ) : vol (point m g τ) = angle m g • anchor m := by
  obtain ⟨a,k,rfl⟩ := ad_decomp g
  rw [point_reduce, map_mul, angle_ad, one_mul, angle_K]
  have hc := isPreconnected_range ((continuous_phase m).comp (continuous_point m k.val))
  have hi : vol (point m k.val I) = (red m k).det • anchor m := by
    have := vol_deck le_rfl (red m k) (point m 1 I)
    rwa [point_deck, one_mul, Vol.reduce_refl] at this
  exact ((phaseIndex m).injective (hc.subsingleton ⟨_,rfl⟩ ⟨_,rfl⟩)).trans hi

lemma phase_point (m g τ) : phase m (point m g τ) = angle m g :=
  (phase_eq ..).mpr (vol_point ..)

lemma range_point (g) (x : (X m).pt ℂ) :
    x ∈ Set.range (point m g) ↔ x.support ∈ Y m ∧ phase m x = angle m g := by
  constructor
  · rintro ⟨τ,rfl⟩
    exact ⟨point_interior ..,phase_point ..⟩
  · rintro ⟨h,e⟩
    obtain ⟨h',τ,rfl⟩ := point_surj h
    rw [phase_point, angle_eq_iff m] at e
    obtain ⟨a,k,hk,rfl⟩ := e
    exact ⟨GLQr.real a • τ, by rw [point_right _ _ hk,point_ad]⟩

lemma vol_point_mul (d : m ≤ n) (g h τ) :
    vol (point m (g*h) τ) = angle m h • (vol (point n g τ)).reduce d := by
  rw [vol_point, vol_point, Vol.reduce_smul, reduce_anchor, reduce_angle,
    map_mul, mul_comm, mul_smul]

end OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization
