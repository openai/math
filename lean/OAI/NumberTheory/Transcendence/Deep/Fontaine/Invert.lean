module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Ainf
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Inverting p, managing scalars and positive de Rham ring

`Inversion` repackages localization away from one element with
explicit ring map. `Invert p R` wraps inverting the integer p,
supporting Qp coefficients when R has Zp coefficients.
Also Zp operation via p-completeness.

`BPos p R` the positive de Rham period ring for a `FontaineBase`:
ξ-adic completion after inverting p.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

variable {p : ℕ} {R S T U : Type*}
variable [CommRing R] [CommRing S] [CommRing T] [CommRing U]

structure Inversion (r : R) (f : R →+* S) : Prop where
  unit : IsUnit (f r)
  clear (x : S) : ∃ (n : ℕ) (a : R), f r ^ n * x = f a
  reflect {a b} : f a = f b → ∃ n : ℕ, r ^ n * a = r ^ n * b

namespace Inversion

lemma iff [Algebra R S] (r : R) :
    Inversion r (algebraMap R S) ↔ IsLocalization.Away r S := by
  constructor
  · intro h
    refine IsLocalization.Away.mk _ h.unit (fun s => ?_) (fun _ _ => h.reflect)
    obtain ⟨n,a,e⟩ := h.clear s
    exact ⟨n,a,(mul_comm ..).trans e⟩
  · intro h
    refine ⟨IsLocalization.Away.algebraMap_isUnit _, fun s => ?_, IsLocalization.Away.exists_of_eq _⟩
    obtain ⟨n,a,e⟩ := IsLocalization.Away.surj r s
    exact ⟨n,a,(mul_comm ..).trans e⟩

lemma mathlib (r : R) : Inversion r (algebraMap R (Localization.Away r)) :=
  (iff r).mpr inferInstance

variable {r : R} {f : R →+* S}

private lemma exists_lift (h : Inversion r f) (g : R →+* T) (u : IsUnit (g r)) :
    ∃ i : S →+* T, ∀ a, i (f a) = g a := by
  let := f.toAlgebra
  have : IsLocalization.Away r S := (iff r).mp h
  exact ⟨_, IsLocalization.Away.lift_eq (S:=S) r u⟩

def lift (h : Inversion r f) (g : R →+* T) (u : IsUnit (g r)) : S →+* T :=
  (h.exists_lift g u).choose

lemma lift_of (h : Inversion r f) (g : R →+* T) (u : IsUnit (g r)) (a) :
    h.lift g u (f a) = g a :=
  (h.exists_lift g u).choose_spec a

lemma ext (h : Inversion r f) {i j : S →+* T}
    (hij : ∀ a, i (f a) = j (f a)) (x) : i x = j x := by
  obtain ⟨n,a,e⟩ := h.clear x
  apply ((h.unit.pow n).map i).mul_right_inj.mp
  rw [← map_mul,e,hij,map_pow,hij,← map_pow,← map_mul,e]

lemma inj (h : Inversion r f) (hr : IsRegular r) : Function.Injective f := by
  intro x y e
  obtain ⟨n,w⟩ := h.reflect e
  exact (hr.pow n).left w

lemma regular (h : Inversion r f) {a : R} (ha : IsRegular a) : IsRegular (f a) := by
  have hl : IsLeftRegular (f a) := by
    intro x y e
    obtain ⟨n,b,hb⟩ := h.clear (x-y)
    have hz : f (a*b) = f (a*0) := by
      rw [map_mul,← hb,mul_left_comm,mul_sub,show f a * x = _ from e]
      simp
    obtain ⟨m,w⟩ := h.reflect hz
    rw [mul_left_comm,mul_left_comm (r^m) a] at w
    have := congrArg f (ha.left w)
    rw [map_mul,map_mul,map_pow] at this
    replace this := (h.unit.pow m).mul_right_inj.mp this
    rw [map_zero,← hb,mul_sub,sub_eq_zero] at this
    exact (h.unit.pow n).mul_right_inj.mp this
  exact ⟨hl, fun _ _ e => hl ((mul_comm ..).trans (e.trans (mul_comm ..)))⟩

lemma dvd_clear (h : Inversion r f) {a x : R} (hx : f a ∣ f x) :
    ∃ n : ℕ, a ∣ r ^ n * x := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨n,b,hb⟩ := h.clear y
  obtain ⟨m,e⟩ := h.reflect (show f (r^n*x) = f (a*b) by
    rw [map_mul,map_pow,hy,mul_left_comm,hb,map_mul])
  exact ⟨m+n, _, by rw [pow_add,mul_assoc,e,mul_left_comm]⟩

lemma map_surj (r' : T) (j : T →+* U) (h : Inversion r' j) (i : S →+* U)
    (u : S) (hu : IsUnit u) (he : i u = j r') (hbase : ∀ t, ∃ x, i x = j t) :
    Function.Surjective i := by
  intro y
  obtain ⟨n,a,e⟩ := h.clear y
  obtain ⟨x,hx⟩ := hbase a
  obtain ⟨z,rfl⟩ : u ^ n ∣ x := (hu.pow n).dvd
  rw [map_mul,map_pow,he] at hx
  exact ⟨z,(h.unit.pow n).mul_right_inj.mp (hx.trans e.symm)⟩

lemma map_bijective (h : Inversion r f) {r' : T} {j : T →+* U}
    (hj : Inversion r' j) (i : S →+* U) (g : R →+* T) (hg : Function.Bijective g)
    (hr : g r = r') (he : ∀ x, i (f x) = j (g x)) :
    Function.Bijective i := by
  constructor
  · intro x y e
    obtain ⟨n,a,ha⟩ := h.clear (x-y)
    obtain ⟨m,w⟩ := hj.reflect (show j (g a) = j (g 0) by
      rw [← he,← ha,map_mul,map_sub,e]; simp)
    rw [← hr,← map_pow,← map_mul,← map_mul] at w
    have := congrArg f (hg.1 w)
    rw [map_mul,map_mul,map_pow] at this
    replace this := (h.unit.pow m).mul_right_inj.mp this
    rw [map_zero,← ha,mul_sub,sub_eq_zero] at this
    exact (h.unit.pow n).mul_right_inj.mp this
  · apply hj.map_surj r' j i (f r) h.unit (by rw [he,hr])
    intro t
    obtain ⟨a,rfl⟩ := hg.2 t
    exact ⟨_, he _⟩

end Inversion

def Invert (p : ℕ) (R : Type*) [CommRing R] :=
  Localization.Away (p : R)
deriving CommRing

namespace Invert

def of (p : ℕ) (R : Type*) [CommRing R] : R →+* Invert p R :=
  algebraMap R (Localization.Away (p : R))

lemma inversion (p : ℕ) (R : Type*) [CommRing R] : Inversion (p : R) (of p R) :=
  Inversion.mathlib _

lemma unit (p : ℕ) (R : Type*) [CommRing R] : IsUnit (p : Invert p R) := by
  simpa only [map_natCast] using (inversion p R).unit

lemma clear (x : Invert p R) : ∃ (n : ℕ) (a : R), (p : Invert p R)^n * x = of p R a := by
  simpa only [map_natCast] using (inversion p R).clear x

lemma inj (hr : IsRegular (p : R)) : Function.Injective (of p R) :=
  (inversion p R).inj hr

def lift (f : R →+* S) (h : IsUnit (p : S)) : Invert p R →+* S :=
  (inversion p R).lift f (by rwa [map_natCast])

lemma lift_of (f : R →+* S) (h : IsUnit (p : S)) (x : R) :
    lift f h (of p R x) = f x :=
  (inversion p R).lift_of _ _ _

lemma ext {f g : Invert p R →+* S} (h : ∀ x, f (of p R x) = g (of p R x)) (y) :
    f y = g y :=
  (inversion p R).ext h y

def map (p : ℕ) (f : R →+* S) : Invert p R →+* Invert p S :=
  lift ((of p S).comp f) (unit p S)

lemma map_of (p : ℕ) (f : R →+* S) (x : R) :
    map p f (of p R x) = of p S (f x) :=
  lift_of _ _ _

lemma map_id (y : Invert p R) : map p (RingHom.id R) y = y :=
  ext (g := RingHom.id _) (map_of _ _) _

lemma map_comp (g : S →+* T) (f : R →+* S) (y : Invert p R) :
    map p (g.comp f) y = map p g (map p f y) :=
  ext (g := (map p g).comp (map p f)) (by
    intro; rw [map_of,RingHom.comp_apply (map p g),map_of,map_of,RingHom.comp_apply]) _

lemma map_surj (p : ℕ) (f : R →+* S) (h : Function.Surjective f) :
    Function.Surjective (map p f) := by
  apply (inversion p S).map_surj _ _ _ _ (unit p R) (by simp)
  intro b
  obtain ⟨a,rfl⟩ := h b
  exact ⟨_, map_of _ _ _⟩

lemma map_kernel (p : ℕ) (f : R →+* S) (a : R) (h : ∀ x, f x = 0 ↔ a ∣ x) (y) :
    map p f y = 0 ↔ of p R a ∣ y := by
  constructor
  · intro hy
    obtain ⟨n,x,hx⟩ := clear y
    obtain ⟨m,w⟩ := (inversion p S).reflect (show of p S (f x) = of p S 0 by
      rw [← map_of,← hx,map_mul,hy,mul_zero,map_zero])
    have hd := map_dvd (of p R) ((h ((p : R)^m*x)).mp (by
      rw [map_mul,map_pow,map_natCast,w,mul_zero]))
    rw [map_mul,map_pow,map_natCast,← hx,← mul_assoc,← pow_add] at hd
    exact ((unit p R).pow (m+n)).dvd_mul_left.mp hd
  · rintro ⟨z,rfl⟩
    rw [map_mul,map_of,(h a).mpr dvd_rfl,map_zero,zero_mul]

end Invert

variable [Fact p.Prime]

namespace PA

lemma adic_Zp (p : ℕ) [Fact p.Prime] :
    AdicOf (p : ℤ) (Int.castRingHom ℤ_[p]) where
  whole := by
    rw [map_natCast,Whole.iff,← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  reflect := by
    intro n x h
    rw [map_natCast] at h
    exact (PadicInt.pow_p_dvd_int_iff n x).mp h
  dense n x := by
    refine ⟨x.appr n, ?_⟩
    rw [map_natCast,map_natCast]
    exact Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)

open Filter Topology in
lemma inv_Qp (p : ℕ) [Fact p.Prime] :
    Inversion (p : ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p]) where
  unit := by
    rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero)
  clear x := by
    have ht : Tendsto (fun n : ℕ => ‖(p : ℚ_[p])‖ ^ n * ‖x‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p:=p))).mul_const ‖x‖
    obtain ⟨n,hn⟩ := (ht.eventually (ge_mem_nhds zero_lt_one)).exists
    exact ⟨n, ⟨(p : ℚ_[p]) ^ n * x, by rw [norm_mul,norm_pow]; exact hn⟩, by rw [map_natCast]; rfl⟩
  reflect h := ⟨0, by rw [Subtype.ext h]⟩

end PA

namespace Whole

def fromZp (h : Whole (p : R)) : ℤ_[p] →+* R :=
  (PA.adic_Zp p).lift (Int.castRingHom R) (by rwa [map_natCast])

lemma zp_ext (h : Whole (p : R)) (i j : ℤ_[p] →+* R) (a) : i a = j a :=
  (PA.adic_Zp p).ext (by rwa [map_natCast,map_natCast])
    (fun _ => (map_intCast ..).trans (map_intCast ..).symm) a

lemma map_zp [Algebra ℤ_[p] R] [Algebra ℤ_[p] S] (h : Whole (p : S))
    (f : R →+* S) (a : ℤ_[p]) :
    f (algebraMap ℤ_[p] R a) = algebraMap ℤ_[p] S a :=
  h.zp_ext (f.comp _) _ a

def asAlg [Algebra ℤ_[p] R] [Algebra ℤ_[p] S] (h : Whole (p : S))
    (f : R →+* S) : R →ₐ[ℤ_[p]] S where
  __ := f
  commutes' := h.map_zp f

lemma asAlg_apply [Algebra ℤ_[p] R] [Algebra ℤ_[p] S] (h : Whole (p : S))
    (f : R →+* S) (x : R) : h.asAlg f x = f x := by rfl

end Whole

instance : Algebra ℤ_[p] (PadicFinish p R) :=
  (PadicFinish.whole p R).fromZp.toAlgebra

namespace Invert

variable [Algebra ℤ_[p] R]

instance : Algebra ℤ_[p] (Invert p R) :=
  ((of p R).comp (algebraMap ℤ_[p] R)).toAlgebra

lemma of_zp (a : ℤ_[p]) : of p R (algebraMap ℤ_[p] R a) = algebraMap ℤ_[p] (Invert p R) a :=
  by rfl

instance : Algebra ℚ_[p] (Invert p R) :=
  ((PA.inv_Qp p).lift (algebraMap ℤ_[p] (Invert p R)) (by rw [map_natCast]; exact unit p R)).toAlgebra

instance : IsScalarTower ℤ_[p] ℚ_[p] (Invert p R) :=
  IsScalarTower.of_algebraMap_eq fun _ => ((PA.inv_Qp p).lift_of ..).symm

instance : Algebra ℚ (Invert p R) :=
  Algebra.compHom _ (algebraMap ℚ ℚ_[p])

lemma qp_ext [Algebra ℚ_[p] S] (f : Invert p R →+* S)
    (h : ∀ a, f (of p R (algebraMap ℤ_[p] R a)) =
      algebraMap ℚ_[p] S (algebraMap ℤ_[p] ℚ_[p] a)) (x : ℚ_[p]) :
    f (algebraMap ℚ_[p] (Invert p R) x) = algebraMap ℚ_[p] S x :=
  (PA.inv_Qp p).ext (i := f.comp _) (fun a => by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, ← of_zp]; exact h a) x

lemma map_qp [Algebra ℤ_[p] S] (f : R →+* S)
    (h : ∀ a, f (algebraMap ℤ_[p] R a) = algebraMap ℤ_[p] S a) (x : ℚ_[p]) :
    map p f (algebraMap ℚ_[p] (Invert p R) x) = algebraMap ℚ_[p] (Invert p S) x :=
  qp_ext _ (by
    intro; rw [map_of,h,of_zp,← IsScalarTower.algebraMap_apply]) x

def mapAlg [Algebra ℤ_[p] S] (f : R →ₐ[ℤ_[p]] S) :
    Invert p R →ₐ[ℚ_[p]] Invert p S where
  __ := map p f.toRingHom
  commutes' := map_qp _ f.commutes

lemma mapAlg_apply [Algebra ℤ_[p] S] (f : R →ₐ[ℤ_[p]] S) (x) :
    mapAlg f x = map p f.toRingHom x := by rfl

end Invert

namespace PA

lemma qp_unit (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Algebra ℚ_[p] R] :
    IsUnit (p : R) := by
  rw [← map_natCast (algebraMap ℚ_[p] R) p]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero)).map _

end PA

namespace AdicOf

variable {r : R} {f : R →+* S}

lemma associate (h : AdicOf r f) {z : R} (h₁ : r ∣ z) (h₂ : z ∣ r) :
    AdicOf z f where
  whole := h.whole.associate (map_dvd _ h₁) (map_dvd _ h₂)
  reflect hx := (pow_dvd_pow_of_dvd h₂ _).trans (h.reflect
    ((pow_dvd_pow_of_dvd (map_dvd _ h₁) _).trans hx))
  dense n y := by
    obtain ⟨x,hx⟩ := h.dense n y
    exact ⟨x,(pow_dvd_pow_of_dvd (map_dvd _ h₂) _).trans hx⟩

lemma exists_iso (h : AdicOf r f) (g : T →+* U) (e : R ≃+* T) (k : AdicOf (e r) g) :
    ∃ i : S ≃+* U, ∀ x, i (f x) = g (e x) := by
  obtain ⟨i,hi⟩ := h.exists_lift (g.comp e.toRingHom) k.whole
  obtain ⟨j,hj⟩ := k.exists_lift (f.comp e.symm.toRingHom)
    (by rw [RingHom.comp_apply]; change Whole (f (e.symm (e r))); rw [e.symm_apply_apply]
        exact h.whole)
  change ∀ x, i (f x) = g (e x) at hi
  change ∀ x, j (g x) = f (e.symm x) at hj
  refine ⟨{ i with invFun := j, left_inv := ?_, right_inv := ?_ }, hi⟩
  · exact fun x => (h.ext (i := RingHom.id _) (j := j.comp i) h.whole
      (by intro; rw [RingHom.comp_apply,hi,hj,e.symm_apply_apply,RingHom.id_apply]) x).symm
  · exact fun x => (k.ext (i := RingHom.id _) (j := i.comp j) k.whole
      (by intro; rw [RingHom.comp_apply,hj,hi,e.apply_symm_apply,RingHom.id_apply]) x).symm

lemma trunc (h : AdicOf r f) (g : S →+* T) (n : ℕ)
    (ker : ∀ a, g (f a) = 0 ↔ r ^ n ∣ a) (x) :
    g x = 0 ↔ f r ^ n ∣ x := by
  have hz : g (f r ^ n) = 0 := by rw [← map_pow,ker]
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := h.dense n x
    have hk := PA.mapSub g ha
    rw [hz,zero_dvd_iff,hx,sub_eq_zero] at hk
    have := map_dvd f ((ker a).mp hk.symm)
    rw [map_pow] at this
    simpa only [sub_add_cancel] using dvd_add ha this
  · rintro ⟨y,rfl⟩; rw [map_mul,hz,zero_mul]

end AdicOf

instance : Algebra ℤ_[p] (Ainf p R) :=
  (Ainf.whole p R).fromZp.toAlgebra

namespace Ainf

lemma map_zp (f : R →+* S) (x : ℤ_[p]) :
    map p f (algebraMap ℤ_[p] _ x) = algebraMap ℤ_[p] _ x :=
  (whole p S).map_zp _ _

lemma θ_zp (R : Type*) [CommRing R] (x : ℤ_[p]) :
    θ (algebraMap ℤ_[p] (Ainf p R) x) = algebraMap ℤ_[p] _ x :=
  (PadicFinish.whole p R).map_zp _ _

lemma φ_zp (R : Type*) [CommRing R] (x : ℤ_[p]) :
    φ (algebraMap ℤ_[p] (Ainf p R) x) = algebraMap ℤ_[p] _ x :=
  (whole p R).map_zp φ.toRingHom _

end Ainf

local notation "B₀" p:arg R:arg => Invert p (Ainf p R)

private def seed (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [FontaineBase p R] :
    Ideal (B₀ p R) :=
  Ideal.span {Invert.of p _ (Ainf.ξ (FontaineBase.root p R))}

def BPos (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [FontaineBase p R] :=
  AdicCompletion (seed p R) (B₀ p R)
deriving CommRing

namespace BPos

variable [FontaineBase p R]

def inc : B₀ p R →+* BPos p R :=
  algebraMap _ (AdicCompletion (seed p R) (B₀ p R))

def of : Ainf p R →+* BPos p R :=
  inc.comp (Invert.of p _)

lemma inc_of (x : Ainf p R) : inc (Invert.of p _ x) = of x := by rfl

lemma adic (e : Cyclo p R) : AdicOf (Invert.of p _ (Ainf.ξ e)) inc := by
  have h : AdicOf (Invert.of p _ (Ainf.ξ (FontaineBase.root p R))) inc :=
    adicOf_mathlib (seed p R) rfl
  exact h.associate (map_dvd _ (Ainf.ξ_dvd ..)) (map_dvd _ (Ainf.ξ_dvd ..))

lemma ξ_whole (e : Cyclo p R) : Whole (of (Ainf.ξ e)) :=
  (adic e).whole

lemma ξ_regular (e : Cyclo p R) : IsRegular (of (Ainf.ξ e)) :=
  (adic e).regular ((Invert.inversion p _).regular (Ainf.ξ_regular e))

instance : Algebra ℚ_[p] (BPos p R) :=
  (inc.comp (algebraMap ℚ_[p] _)).toAlgebra

instance : Algebra ℤ_[p] (BPos p R) :=
  Algebra.compHom _ (algebraMap ℤ_[p] ℚ_[p])

instance : IsScalarTower ℤ_[p] ℚ_[p] (BPos p R) :=
  IsScalarTower.of_algebraMap_eq fun _ => by rfl

instance : Algebra ℚ (BPos p R) :=
  Algebra.compHom _ (algebraMap ℚ ℚ_[p])

lemma inc_qp (x : ℚ_[p]) :
    inc (algebraMap ℚ_[p] (B₀ p R) x) = algebraMap ℚ_[p] _ x :=
  by rfl

lemma of_zp (x : ℤ_[p]) :
    of (algebraMap ℤ_[p] (Ainf p R) x) = algebraMap ℤ_[p] _ x := by
  rw [← inc_of,Invert.of_zp,IsScalarTower.algebraMap_apply _ ℚ_[p],inc_qp,
    ← IsScalarTower.algebraMap_apply]

lemma ext (e : Cyclo p R) {i j : BPos p R →+* S}
    (hs : Whole (i (of (Ainf.ξ e)))) (h : ∀ x, i (of x) = j (of x)) (y) :
    i y = j y :=
  (adic e).ext hs (Invert.ext (f := i.comp inc) (g := j.comp inc) h) y

lemma exists_lift (e : Cyclo p R) (f : Ainf p R →+* S)
    (u : IsUnit (p : S)) (hs : Whole (f (Ainf.ξ e))) :
    ∃ i : BPos p R →+* S, ∀ x, i (of x) = f x := by
  obtain ⟨i,h⟩ := (adic e).exists_lift (Invert.lift f u) (by rwa [Invert.lift_of])
  exact ⟨i, fun x => by rw [← inc_of,h,Invert.lift_of]⟩

lemma exists_liftAlg [Algebra ℚ_[p] S] (e : Cyclo p R) (f : Ainf p R →+* S)
    (comm : ∀ a, f (algebraMap ℤ_[p] _ a) = algebraMap ℚ_[p] _ (algebraMap ℤ_[p] ℚ_[p] a))
    (hs : Whole (f (Ainf.ξ e))) :
    ∃ i : BPos p R →ₐ[ℚ_[p]] S, ∀ x, i (of x) = f x := by
  obtain ⟨i,h⟩ := exists_lift e f (PA.qp_unit _ _) hs
  refine ⟨{ i with commutes' := ?_ }, h⟩
  intro a
  exact (PA.inv_Qp p).ext (i := i.comp (algebraMap ℚ_[p] _)) (j := algebraMap ℚ_[p] S)
    (fun _ => by rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply,← of_zp,h,comm]) a

variable (p R) in
def fil (n : ℕ) : Ideal (BPos p R) :=
  Ideal.span {of (Ainf.ξ (FontaineBase.root p R)) ^ n}

lemma mem_fil (e : Cyclo p R) (n) (x) :
    x ∈ fil p R n ↔ of (Ainf.ξ e) ^ n ∣ x := by
  rw [fil,Ideal.mem_span_singleton]
  constructor
  · exact fun h => (pow_dvd_pow_of_dvd (map_dvd _ (Ainf.ξ_dvd ..)) n).trans h
  · exact fun h => (pow_dvd_pow_of_dvd (map_dvd _ (Ainf.ξ_dvd ..)) n).trans h

variable (p R) in
lemma fil_zero : fil p R 0 = ⊤ := by simp [fil]

variable (p R) in
lemma fil_mul (m n : ℕ) : fil p R m * fil p R n = fil p R (m+n) := by
  simp only [fil,pow_add,Ideal.span_singleton_mul_span_singleton]

variable (p R) in
lemma fil_anti : Antitone (fil p R) := by
  intro m n h x hx
  rw [mem_fil (FontaineBase.root p R)] at hx ⊢
  exact (pow_dvd_pow _ h).trans hx

section Map

variable [FontaineBase p S] [FontaineBase p T]

private lemma exists_map (f : R →+* S) :
    ∃ i : BPos p R →ₐ[ℚ_[p]] BPos p S, ∀ x, i (of x) = of (Ainf.map p f x) := by
  exact exists_liftAlg (FontaineBase.root p R) (of.comp (Ainf.map p f))
    (by intro; rw [RingHom.comp_apply,Ainf.map_zp,of_zp,← IsScalarTower.algebraMap_apply])
    (by rw [RingHom.comp_apply,Ainf.map_ξ]; exact ξ_whole _)

variable (p) in
def map (f : R →+* S) : BPos p R →ₐ[ℚ_[p]] BPos p S :=
  (exists_map f).choose

lemma map_of (f : R →+* S) (x : Ainf p R) :
    map p f (of x) = of (Ainf.map p f x) :=
  (exists_map f).choose_spec x

lemma map_inc (f : R →+* S) (x : B₀ p R) :
    map p f (inc x) = inc (Invert.map p (Ainf.map p f) x) := by
  apply Invert.ext (f := (map p f).toRingHom.comp inc)
    (g := inc.comp (Invert.map p (Ainf.map p f))) _ x
  intro a
  change map p f (inc _) = inc (Invert.map p _ _)
  rw [inc_of,map_of,Invert.map_of,inc_of]

lemma map_fil (f : R →+* S) {n x} (hx : x ∈ fil p R n) :
    map p f x ∈ fil p S n := by
  rw [mem_fil (FontaineBase.root p R)] at hx
  have h := map_dvd (map p f) hx
  rw [map_pow,map_of,Ainf.map_ξ,← mem_fil] at h
  exact h

lemma map_id (x : BPos p R) : map p (RingHom.id R) x = x := by
  refine (ext (FontaineBase.root p R) (i := RingHom.id _)
    (j := (map p (RingHom.id R)).toRingHom) (ξ_whole _) ?_ x).symm
  intro a
  change of a = map p _ (of a)
  rw [map_of,Ainf.map_id]

lemma map_comp (g : S →+* T) (f : R →+* S) (x : BPos p R) :
    map p (g.comp f) x = map p g (map p f x) := by
  refine ext (FontaineBase.root p R) (i := (map p (g.comp f)).toRingHom)
    (j := (map p g).toRingHom.comp (map p f).toRingHom) ?_ ?_ x
  · change Whole (map p (g.comp f) _)
    rw [map_of,Ainf.map_ξ]
    exact ξ_whole _
  · intro
    change map p (g.comp f) _ = map p g (map p f _)
    rw [map_of,map_of,map_of,Ainf.map_comp]

end Map

private lemma exists_theta :
    ∃ i : BPos p R →ₐ[ℚ_[p]] Invert p (PadicFinish p R),
      ∀ x, i (inc x) = Invert.map p Ainf.θ x := by
  let e := FontaineBase.root p R
  obtain ⟨i,h⟩ := (adic e).exists_lift (Invert.map p Ainf.θ)
    (by rw [Invert.map_of,Ainf.θ_ξ,map_zero]; exact Whole.of_nilpotent ⟨1,pow_one 0⟩)
  refine ⟨{ i with commutes' := ?_ }, h⟩
  intro a
  change i _ = _
  rw [← inc_qp,h,Invert.map_qp _ (Ainf.θ_zp R)]

def theta : BPos p R →ₐ[ℚ_[p]] Invert p (PadicFinish p R) :=
  exists_theta.choose

lemma theta_inc (x : B₀ p R) : theta (inc x) = Invert.map p Ainf.θ x :=
  exists_theta.choose_spec x

lemma theta_of (x : Ainf p R) : theta (of x) = Invert.of p _ (Ainf.θ x) := by
  rw [← inc_of, theta_inc, Invert.map_of]

lemma theta_surj : Function.Surjective (theta (p:=p) (R:=R)) := by
  intro y
  obtain ⟨x,rfl⟩ := Invert.map_surj p Ainf.θ Ainf.θ_surj y
  exact ⟨_, theta_inc _⟩

lemma theta_zero (e : Cyclo p R) (x) :
    theta x = 0 ↔ of (Ainf.ξ e) ∣ x := by
  have h : ∀ a, theta (inc a) = 0 ↔ Invert.of p _ (Ainf.ξ e)^1 ∣ a := by
    intro
    rw [theta_inc,pow_one,Invert.map_kernel _ _ _ (Ainf.θ_zero e)]
  rw [← inc_of,← pow_one (inc _)]
  exact (adic e).trunc theta.toRingHom 1 h x

lemma theta_map [FontaineBase p S] (f : R →+* S) (x : BPos p R) :
    theta (map p f x) = Invert.map p (PadicFinish.map p f) (theta x) := by
  refine ext (FontaineBase.root p R) (i := theta.toRingHom.comp (map p f).toRingHom)
    (j := (Invert.map p _).comp theta.toRingHom) ?_ ?_ x
  · change Whole (theta (map p f _))
    rw [map_of,Ainf.map_ξ,theta_of,Ainf.θ_ξ,map_zero]
    exact Whole.of_nilpotent ⟨1,pow_one 0⟩
  · intro a
    change theta (map p f _) = Invert.map p _ (theta _)
    rw [map_of,theta_of,Ainf.θ_map,theta_of,Invert.map_of]

lemma map_of_ξ (f : R →+* S) [FontaineBase p S] (e : Cyclo p R) :
    map p f (of (Ainf.ξ e)) = of (Ainf.ξ (e.map f)) := by
  rw [map_of,Ainf.map_ξ]

end BPos

/-! Invariance under maps inducing isomorphisms modulo p. -/

lemma Whole.map_bij {r : R} (hr : Whole r) (f : R →+* S) (hs : Whole (f r))
    (reg : IsRegular (f r))
    (a : R →+* T) (b : S →+* U)
    (ka : ∀ x, a x = 0 ↔ r ∣ x) (sa : Function.Surjective a)
    (kb : ∀ x, b x = 0 ↔ f r ∣ x)
    (g : T →+* U) (hg : Function.Bijective g) (e : ∀ x, b (f x) = g (a x)) :
    Function.Bijective f := by
  constructor
  · apply hr.injective f reg
    intro x hx
    exact (ka x).mp (hg.1 (by rw [map_zero,← e,kb]; exact hx))
  · apply hr.surj f hs
    intro y
    obtain ⟨z,hz⟩ := hg.2 (b y)
    obtain ⟨x,rfl⟩ := sa z
    exact ⟨x, by rw [← kb,map_sub,e,hz,sub_self]⟩

omit [Fact p.Prime] in
lemma PadicFinish.map_bij (f : R →+* S) (hs : IsRegular (p : S))
    (h : Function.Bijective (Red.map p f)) :
    Function.Bijective (map p f) := by
  have sq (z) : Red.map p (map p f) (Red.map p (of p R) z) =
      Red.map p (of p S) (Red.map p f z) := by
    obtain ⟨x,rfl⟩ := Red.surj _ _ z
    simp only [Red.map_of,map_of]
  have h' : Function.Bijective (Red.map p (map p f)) := by
    constructor
    · intro x y e
      obtain ⟨a,rfl⟩ := (Red.map_complete p R).2 x
      obtain ⟨b,rfl⟩ := (Red.map_complete p R).2 y
      rw [sq,sq] at e
      rw [h.1 ((Red.map_complete p S).1 e)]
    · intro y
      obtain ⟨b,rfl⟩ := (Red.map_complete p S).2 y
      obtain ⟨a,rfl⟩ := h.2 b
      exact ⟨_,sq a⟩
  exact (whole p R).map_bij _ (by rw [map_natCast]; exact whole _ _)
    (by rw [map_natCast]; exact regular hs) (Red.of p _) (Red.of p _)
    (fun _ => Red.zero) (Red.surj _ _) (fun _ => by rw [Red.zero,map_natCast])
    _ h' (fun _ => (Red.map_of ..).symm)

omit [Fact p.Prime] in
lemma Invert.map_bij (p : ℕ) (f : R →+* S) (h : Function.Bijective f) :
    Function.Bijective (map p f) :=
  (inversion p R).map_bijective (inversion p S) _ f h (map_natCast _ _) (map_of _ _)

lemma Tilt.map_bij (f : R →+* S) (h : Function.Bijective (Red.map p f)) :
    Function.Bijective (map p f) := by
  constructor
  · intro x y e
    exact ext (fun _ => h.1 (by rw [← at_map,e,at_map]))
  · intro y
    choose x hx using fun n => h.2 (atN n y)
    exact ⟨seq x (fun _ => h.1 (by rw [map_pow,hx,hx,rule])),
      ext (fun _ => by rw [at_map,at_seq,hx])⟩

lemma Ainf.map_bij (f : R →+* S) (h : Function.Bijective (Red.map p f)) :
    Function.Bijective (map p f) :=
  (whole p R).map_bij _ (by rw [map_natCast]; exact whole _ _)
    (by rw [map_natCast]; exact regular _ _) red red (fun _ => red_zero) red_surj
    (fun _ => by rw [red_zero,map_natCast]) _ (Tilt.map_bij _ h) (red_map f)

namespace BPos

variable [FontaineBase p R] [hs : FontaineBase p S]

lemma map_bij (f : R →+* S) (h : Function.Bijective (Red.map p f)) :
    Function.Bijective (map p f) := by
  let e := FontaineBase.root p R
  have k : (map p f).toRingHom (of (Ainf.ξ e)) = of (Ainf.ξ (e.map f)) := map_of_ξ f e
  exact (ξ_whole e).map_bij (map p f).toRingHom (by rw [k]; exact ξ_whole _)
    (by rw [k]; exact ξ_regular _) theta.toRingHom theta.toRingHom
    (theta_zero e) theta_surj (fun _ => by rw [k]; exact theta_zero _ _)
    _ (Invert.map_bij _ _ (PadicFinish.map_bij _ hs.regular h)) (theta_map f)

end BPos

end

end OAI.NumberTheory.Transcendence.Deep
