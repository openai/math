module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Plus
public import Mathlib.RingTheory.Perfectoid.BDeRham

/-!
# The de Rham field

BD is the fraction field of BDPlus; algebra tower over Qpbar.
Characterized by inverting any parameter. Filtration `BD.fil p i`
for integer i. Local Galois action. Canonical isomorphisms to
Mathlib's positive and full rings.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

open Arith.Local

def BD (p : ℕ) [Fact p.Prime] := FractionRing (BDPlus p)
deriving Field

variable {p : ℕ} [Fact p.Prime]

instance : IsScalarTower ℤ_[p] (Qpbar p) (BDPlus p) :=
  IsScalarTower.to₁₃₄ _ ℚ_[p] _ _

namespace BD

@[no_expose] instance : Algebra (BDPlus p) (BD p) :=
  inferInstanceAs (Algebra (BDPlus p) (FractionRing (BDPlus p)))

instance : Algebra (Qpbar p) (BD p) := Algebra.compHom _ (algebraMap _ (BDPlus p))
instance : Algebra ℚ_[p] (BD p) := Algebra.compHom _ (algebraMap _ (BDPlus p))
instance : Algebra ℤ_[p] (BD p) := Algebra.compHom _ (algebraMap _ (BDPlus p))

instance : IsScalarTower (Qpbar p) (BDPlus p) (BD p) :=
  IsScalarTower.of_algebraMap_eq fun _ => by rfl
instance : IsScalarTower ℚ_[p] (BDPlus p) (BD p) :=
  IsScalarTower.of_algebraMap_eq fun _ => by rfl
instance : IsScalarTower ℤ_[p] (BDPlus p) (BD p) :=
  IsScalarTower.of_algebraMap_eq fun _ => by rfl

instance : IsScalarTower ℚ_[p] (Qpbar p) (BD p) :=
  IsScalarTower.to₁₂₄ _ _ (BDPlus p) _
instance : IsScalarTower ℤ_[p] ℚ_[p] (BD p) :=
  IsScalarTower.to₁₂₄ _ _ (BDPlus p) _
instance : IsScalarTower ℤ_[p] (Qpbar p) (BD p) :=
  IsScalarTower.to₁₃₄ _ ℚ_[p] _ _

instance : CharZero (BD p) :=
  (RingHom.charZero_iff (algebraMap ℚ_[p] (BD p)).injective).mp inferInstance

instance : IsFractionRing (BDPlus p) (BD p) := by
  change IsFractionRing (BDPlus p) (FractionRing (BDPlus p))
  infer_instance

def inc (p : ℕ) [Fact p.Prime] : BDPlus p →ₐ[Qpbar p] BD p :=
  IsScalarTower.toAlgHom _ _ _

lemma inc_apply (x : BDPlus p) : inc p x = algebraMap _ _ x := by rfl

lemma inj (p : ℕ) [Fact p.Prime] : Function.Injective (inc p) := by
  simp only [Function.Injective,inc_apply]
  exact IsFractionRing.injective _ _

lemma inc_ne {x : BDPlus p} (hx : x ≠ 0) : inc p x ≠ 0 :=
  (map_ne_zero_iff _ (inj p)).mpr hx

/-- A parameter of the DVR. -/
abbrev Parameter (r : BDPlus p) := Trait r (BDPlus.θ p).toRingHom

variable {r s : BDPlus p}

lemma parameter_ne (hr : Parameter r) : inc p r ≠ 0 :=
  inc_ne hr.regular.ne_zero

lemma inversion (hr : Parameter r) : Inversion r (inc p).toRingHom where
  unit := isUnit_iff_ne_zero.mpr (parameter_ne hr)
  clear x := by
    obtain ⟨a,b,b0,h⟩ := IsFractionRing.div_surjective (BDPlus p) x
    have bn := nonZeroDivisors.ne_zero b0
    have hx : x * inc p b = inc p a :=
      (div_eq_iff (inc_ne bn)).mp h |>.symm
    obtain ⟨n,u,rfl⟩ := hr.factor bn
    refine ⟨n, a * (↑u⁻¹), ?_⟩
    change (inc p r)^n * x = inc p _
    rw [mul_comm,map_mul (inc p) a,← hx,mul_assoc,← map_mul,
      mul_assoc,Units.mul_inv,mul_one,map_pow]
  reflect h := ⟨0, by rw [inj p h]⟩

def std (p : ℕ) [Fact p.Prime] : BDPlus p :=
  BDPlus.ξ (FontaineBase.root p _)

lemma std_param (p : ℕ) [Fact p.Prime] : Parameter (std p) := by
  unfold std; exact BDPlus.trait _

lemma param_dvd (hr : Parameter r) (hs : Parameter s) : r ∣ s :=
  (hr.ker s).mp ((hs.ker s).mpr dvd_rfl)

lemma parameter_of_dvd (hr : Parameter r) (h₁ : r ∣ s) (h₂ : s ∣ r) : Parameter s where
  whole := hr.whole.associate h₁ h₂
  regular := IsRegular.of_ne_zero (ne_zero_of_dvd_ne_zero hr.regular.ne_zero h₂)
  ker x := (hr.ker x).trans ⟨fun h => h₂.trans h, fun h => h₁.trans h⟩
  surj := hr.surj

lemma ext {S : Type*} [CommRing S] {i j : BD p →+* S}
    (h : ∀ a, i (inc p a) = j (inc p a)) (x) : i x = j x :=
  (inversion (std_param p)).ext h x

lemma factor (hr : Parameter r) {x : BD p} (h : x ≠ 0) :
    ∃ (i : ℤ) (u : (BDPlus p)ˣ), x = inc p r ^ i * inc p u := by
  have rn := parameter_ne hr
  obtain ⟨m,a,e⟩ := (inversion hr).clear x
  change inc p r ^ m * x = inc p a at e
  have an : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at e
    exact mul_ne_zero (pow_ne_zero m rn) h e
  obtain ⟨n,u,rfl⟩ := hr.factor an
  refine ⟨(n:ℤ)-m,u,mul_left_cancel₀ (pow_ne_zero m rn) ?_⟩
  rw [e,map_mul,map_pow,← mul_assoc,← zpow_natCast _ m,
    ← zpow_add₀ rn,add_sub_cancel,zpow_natCast]

private lemma span_mem (y x : BD p) :
    x ∈ Submodule.span (BDPlus p) {y} ↔ ∃ a, x = y * inc p a := by
  rw [Submodule.mem_span_singleton]
  exact exists_congr fun a => by rw [Algebra.smul_def,inc_apply,mul_comm]; exact eq_comm

private lemma span_le (hr : Parameter r) (hs : Parameter s) (i : ℤ) :
    Submodule.span (BDPlus p) {inc p s ^ i} ≤ Submodule.span (BDPlus p) {inc p r ^ i} := by
  rw [Submodule.span_singleton_le_iff_mem,span_mem]
  cases i with
  | ofNat n =>
    obtain ⟨u,e⟩ := pow_dvd_pow_of_dvd (param_dvd hr hs) n
    exact ⟨u, by rw [Int.ofNat_eq_natCast,zpow_natCast,zpow_natCast,← map_pow,e,map_mul,map_pow]⟩
  | negSucc n =>
    obtain ⟨u,e⟩ := pow_dvd_pow_of_dvd (param_dvd hs hr) (n+1)
    have rn := pow_ne_zero (n+1) (parameter_ne hr)
    have sn := pow_ne_zero (n+1) (parameter_ne hs)
    refine ⟨u, ?_⟩
    rw [zpow_negSucc,zpow_negSucc,eq_inv_mul_iff_mul_eq₀ rn,
      mul_inv_eq_iff_eq_mul₀ sn,← map_pow,e,map_mul,map_pow,mul_comm]

def fil (p : ℕ) [Fact p.Prime] (i : ℤ) : Submodule (BDPlus p) (BD p) :=
  Submodule.span _ {inc p (std p) ^ i}

lemma fil_eq (hr : Parameter r) (i : ℤ) : fil p i = Submodule.span _ {inc p r ^ i} :=
  le_antisymm (span_le hr (std_param p) _) (span_le (std_param p) hr _)

lemma mem_fil (hr : Parameter r) (i : ℤ) (x) :
    x ∈ fil p i ↔ ∃ a, x = inc p r ^ i * inc p a :=
  by rw [fil_eq hr,span_mem]

lemma fil_zero (x : BD p) : x ∈ fil p 0 ↔ ∃ a, inc p a = x := by
  rw [mem_fil (std_param p)]
  exact exists_congr fun _ => by rw [zpow_zero,one_mul,eq_comm]

lemma inc_fil_zero (a : BDPlus p) : inc p a ∈ fil p 0 :=
  (fil_zero _).mpr ⟨_, rfl⟩

lemma mul_fil {i j : ℤ} {x y : BD p} (hx : x ∈ fil p i) (hy : y ∈ fil p j) :
    x*y ∈ fil p (i+j) := by
  rw [mem_fil (std_param p)] at hx hy ⊢
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b, by rw [zpow_add₀ (parameter_ne (std_param p)),map_mul,mul_mul_mul_comm]⟩

lemma zpow_fil (hr : Parameter r) (i : ℤ) : inc p r ^ i ∈ fil p i :=
  (mem_fil hr _ _).mpr ⟨1, by rw [map_one,mul_one]⟩

lemma shift_fil (hr : Parameter r) (i j : ℤ) (x) :
    inc p r ^ i * x ∈ fil p (i+j) ↔ x ∈ fil p j := by
  refine ⟨fun h => ?_, mul_fil (zpow_fil hr i)⟩
  have := mul_fil (zpow_fil hr (-i)) h
  rwa [← mul_assoc,← zpow_add₀ (parameter_ne hr),neg_add_cancel,zpow_zero,
    one_mul,neg_add_cancel_left] at this

lemma inc_fil (hr : Parameter r) (n : ℕ) (a) :
    inc p a ∈ fil p (n : ℤ) ↔ r ^ n ∣ a := by
  rw [mem_fil hr,zpow_natCast,← map_pow,dvd_def]
  exact exists_congr fun _ => by rw [← map_mul,(inj p).eq_iff]

lemma inc_fil_nat (n : ℕ) (a : BDPlus p) :
    inc p a ∈ fil p (n : ℤ) ↔ a ∈ BPos.fil p _ n := by
  let e := FontaineBase.root p (integers ℂ_[p])
  rw [inc_fil (BDPlus.trait e),BPos.mem_fil e,BDPlus.ξ_def]

lemma inc_fil_one (a : BDPlus p) : inc p a ∈ fil p 1 ↔ BDPlus.θ p a = 0 := by
  rw [← Int.natCast_one,inc_fil (std_param p),pow_one]
  exact ((std_param p).ker a).symm

lemma fil_anti (p : ℕ) [Fact p.Prime] : Antitone (fil p) := by
  intro i j hij x hx
  let n := (j-i).toNat
  have he : j = i+(n : ℤ) := by dsimp [n]; omega
  rw [mem_fil (std_param p)] at hx ⊢
  obtain ⟨a,rfl⟩ := hx
  refine ⟨std p ^ n * a, ?_⟩
  nth_rw 1 [he]
  rw [zpow_add₀ (parameter_ne (std_param p)),zpow_natCast,map_mul,map_pow,mul_assoc]

lemma factor_fil (hr : Parameter r) (u : BDPlus p) (hu : IsUnit u) (i j : ℤ) :
    inc p r ^ i * inc p u ∈ fil p j ↔ j ≤ i := by
  constructor
  · intro h
    by_contra! hj
    have hw := fil_anti p (show i+1 ≤ j by omega) h
    rw [shift_fil hr,inc_fil_one] at hw
    exact (BDPlus.isUnit u).mp hu hw
  · intro h
    exact fil_anti p h ((mem_fil hr _ _).mpr ⟨_,rfl⟩)

lemma alg_fil (a : Qpbar p) (i : ℤ) :
    algebraMap (Qpbar p) (BD p) a ∈ fil p i ↔ i ≤ 0 ∨ a = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [← (inc p).commutes,or_iff_left ha]
  have h := factor_fil (std_param p) _ ((isUnit_iff_ne_zero.mpr ha).map (algebraMap _ _)) 0 i
  rwa [zpow_zero,one_mul] at h

lemma smul_fil (a : Qpbar p) {i x} (h : x ∈ fil p i) :
    a • x ∈ fil p i :=
  ((fil p i).restrictScalars (Qpbar p)).smul_mem a h

lemma sep {x : BD p} (h : ∀ i, x ∈ fil p i) : x = 0 := by
  by_contra hn
  obtain ⟨i,u,rfl⟩ := factor (std_param p) hn
  have := (factor_fil (std_param p) _ u.isUnit i (i+1)).mp (h _)
  omega

lemma exhaustive (x : BD p) : ∃ i, x ∈ fil p i := by
  by_cases h : x = 0
  · exact ⟨0,h ▸ (fil p 0).zero_mem⟩
  obtain ⟨i,u,e⟩ := factor (std_param p) h
  exact ⟨i,(mem_fil (std_param p) i x).mpr ⟨_,e⟩⟩

/-! Galois action. -/

private lemma exists_act (g : GQp p) :
    ∃ σ : BD p ≃ₐ[ℚ_[p]] BD p, ∀ a, σ (inc p a) = inc p (BDPlus.act g a) := by
  let e := FontaineBase.root p (integers ℂ_[p])
  let d := e.map (galInt g)
  let s := (BDPlus.act g).toAlgHom.toRingHom
  have hs : s (BDPlus.ξ e) = BDPlus.ξ d := BDPlus.act_ξ g e
  have i := inversion (BDPlus.trait e)
  have j := inversion (BDPlus.trait d)
  let f := (inc p).toRingHom.comp s
  have u : IsUnit (f (BDPlus.ξ e)) := by
    rw [show f _ = (inc p).toRingHom (s (BDPlus.ξ e)) from rfl, hs]
    exact j.unit
  let a := i.lift f u
  have h (x) : a (inc p x) = inc p (s x) := i.lift_of _ _ _
  have hb := i.map_bijective j a s (BDPlus.act g).bijective hs h
  have hc (x : ℚ_[p]) : a (algebraMap _ _ x) = algebraMap _ _ x := by
    rw [IsScalarTower.algebraMap_apply _ (BDPlus p), ← inc_apply,h]
    rw [show s _ = algebraMap ℚ_[p] _ x from (BDPlus.act g).commutes x]
  let a' : BD p →ₐ[ℚ_[p]] BD p := { a with commutes' := hc }
  exact ⟨AlgEquiv.ofBijective a' hb,h⟩

def act (g : GQp p) : BD p ≃ₐ[ℚ_[p]] BD p := (exists_act g).choose

lemma act_inc (g : GQp p) (a) : act g (inc p a) = inc p (BDPlus.act g a) :=
  (exists_act g).choose_spec a

lemma act_mul (g h : GQp p) (x) : act (g*h) x = act g (act h x) := by
  refine ext (i := (act (g*h)).toAlgHom.toRingHom)
    (j := ((act h).trans (act g)).toAlgHom.toRingHom) ?_ x
  intro a
  change act (g*h) _ = act g (act h _)
  rw [act_inc,BDPlus.act_mul,act_inc,act_inc]

lemma act_one (x : BD p) : act (1 : GQp p) x = x := by
  refine ext (i := (act (1 : GQp p)).toAlgHom.toRingHom) (j := RingHom.id _) ?_ x
  intro a
  change act (1 : GQp p) _ = inc p a
  rw [act_inc,BDPlus.act_one]

lemma act_inv (g : GQp p) : act g⁻¹ = (act g).symm := by
  apply AlgEquiv.ext
  intro x
  apply (act g).injective
  rw [← act_mul,mul_inv_cancel,act_one,AlgEquiv.apply_symm_apply]

lemma act_alg (g : GQp p) (a : Qpbar p) :
    act g (algebraMap (Qpbar p) _ a) = algebraMap (Qpbar p) _ (g a) := by
  rw [← (inc p).commutes,act_inc,BDPlus.act_alg,(inc p).commutes]

lemma act_smul (g : GQp p) (a : Qpbar p) (x : BD p) :
    act g (a • x) = (g a) • act g x := by
  rw [Algebra.smul_def,map_mul,act_alg,Algebra.smul_def]

private lemma act_mem (g : GQp p) {i x} (h : x ∈ fil p i) : act g x ∈ fil p i := by
  let e := FontaineBase.root p (integers ℂ_[p])
  rw [mem_fil (BDPlus.trait e)] at h
  obtain ⟨a,rfl⟩ := h
  rw [map_mul,map_zpow₀,act_inc,act_inc,BDPlus.act_ξ,
    mem_fil (BDPlus.trait (e.map (galInt g)))]
  exact ⟨_,rfl⟩

lemma act_fil (g : GQp p) (i x) : act g x ∈ fil p i ↔ x ∈ fil p i := by
  refine ⟨fun h => ?_, act_mem g⟩
  have := act_mem g⁻¹ h
  rwa [← act_mul,inv_mul_cancel,act_one] at this

open Cardinal in
lemma card (p : ℕ) [Fact p.Prime] : #(BD p) ≤ 𝔠 := by
  have h : Function.Surjective (fun a : BDPlus p × BDPlus p => inc p a.1 / inc p a.2) := by
    intro x
    obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective (BDPlus p) x
    exact ⟨(a,b),e⟩
  refine (mk_le_of_surjective h).trans ?_
  rw [mk_prod,lift_id]
  exact (mul_le_mul' (BDPlus.card p) (BDPlus.card p)).trans (by simp)

end BD

/-! Identification with Mathlib. We characterize the isomorphisms
on the maps from Ainf (via its canonical Witt identification). -/

namespace Inversion

variable {R S T U : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

lemma exists_iso {r : R} {f : R →+* S} {t : T} {j : T →+* U}
    (h : Inversion r f) (hj : Inversion t j) (e : R ≃+* T) (hr : e r = t) :
    ∃ i : S ≃+* U, ∀ a, i (f a) = j (e a) := by
  have hu : IsUnit ((j.comp e.toRingHom) r) := by
    change IsUnit (j (e r))
    rw [hr]
    exact hj.unit
  let i := h.lift _ hu
  have hi a : i (f a) = j (e a) := h.lift_of _ hu a
  exact ⟨RingEquiv.ofBijective i (h.map_bijective hj i e.toRingHom e.bijective hr hi), hi⟩

lemma kernel {r : R} {f : R →+* S} (h : Inversion r f) (j : S →+* T)
    (a : R) (k : ∀ x, j (f x) = 0 ↔ a ∣ x) :
    RingHom.ker j = Ideal.span {f a} := by
  ext y
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro hy
    obtain ⟨n,x,e⟩ := h.clear y
    have hd := map_dvd f ((k x).mp (by rw [← e,map_mul,hy,mul_zero]))
    rw [← e] at hd
    exact (h.unit.pow n).dvd_mul_left.mp hd
  · rintro ⟨z,rfl⟩
    rw [map_mul,(k a).mpr dvd_rfl,zero_mul]

lemma closure (s : Set R) {r : R} (hr : r ∈ s) (hd : ∀ a ∈ s, a ∣ r) :
    Inversion r (algebraMap R (Localization (Submonoid.closure s))) := by
  let M := Submonoid.closure s
  have hp {a : R} (ha : a ∈ M) : ∃ n : ℕ, a ∣ r ^ n := by
    refine Submonoid.closure_induction (motive := fun x _ => ∃ n : ℕ, x ∣ r ^ n)
      (fun x hx => ⟨1,by rw [pow_one]; exact hd x hx⟩) ⟨0,one_dvd _⟩ ?_ ha
    rintro x y _ _ ⟨n,h⟩ ⟨m,k⟩
    exact ⟨n+m, by rw [pow_add]; exact mul_dvd_mul h k⟩
  constructor
  · exact IsLocalization.map_units (Localization M) (⟨r,Submonoid.subset_closure hr⟩ : M)
  · intro x
    obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj M x
    obtain ⟨n,c,hc⟩ := hp b.prop
    exact ⟨n,a*c,by
      rw [← map_pow,hc,mul_comm _ x,map_mul,map_mul,← mul_assoc]
      exact congrArg (· * _) e⟩
  · intro a b e
    obtain ⟨d,h⟩ := IsLocalization.exists_of_eq (M := M) e
    obtain ⟨n,c,hc⟩ := hp d.prop
    exact ⟨n,by rw [hc,mul_comm _ c,mul_assoc,mul_assoc,h]⟩

end Inversion

namespace BDModel

variable {R : Type*} [CommRing R] [Fact ¬ IsUnit (p : R)]
    [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "W" => WittVector p (PreTilt R p)
local notation "B" => Localization.Away (p : W)
local notation "D" => BDeRhamPlus R p
local notation "I" => RingHom.ker (fontaineThetaInvertP R p)

@[expose] def plusRaw : B →+* D :=
  algebraMap _ (AdicCompletion I B)

/-- Mathlib positive ring's map from our Ainf. -/
@[expose] def plusOf : Ainf p R →+* D :=
  plusRaw.comp ((algebraMap W B).comp Ainf.mathlib.toRingHom)

private lemma theta_raw (x : W) :
    fontaineThetaInvertP R p (algebraMap W B x) =
      algebraMap R (Localization.Away (p : R)) (WittVector.fontaineTheta R p x) := by
  unfold fontaineThetaInvertP Localization.awayLift
  rw [IsLocalization.Away.lift_eq,RingHom.comp_apply]

variable [hb : FontaineBase p R]

private lemma theta_ker (e : Cyclo p R) :
    I = Ideal.span {algebraMap W B (Ainf.mathlib (Ainf.ξ e))} := by
  apply (Inversion.mathlib _).kernel
  intro y
  rw [theta_raw,map_eq_zero_iff _ ((Inversion.mathlib _).inj hb.regular)]
  obtain ⟨x,rfl⟩ := Ainf.mathlib.surjective y
  have hw := (Whole.iff (p : R)).mpr inferInstance
  rw [← Ainf.full_mathlib hw,Ainf.full_zero _ e]
  refine ⟨map_dvd _, fun h => ?_⟩
  simpa only [RingEquiv.symm_apply_apply] using map_dvd Ainf.mathlib.symm h

lemma exists_plusIso :
    ∃ i : BPos p R ≃+* D, ∀ x, i (BPos.of x) = plusOf x := by
  let e := FontaineBase.root p R
  obtain ⟨j,hj⟩ := (Invert.inversion p (Ainf p R)).exists_iso (Inversion.mathlib (p : W))
    Ainf.mathlib (map_natCast _ _)
  have had : AdicOf (j (Invert.of p _ (Ainf.ξ e))) plusRaw := by
    rw [hj]
    exact adicOf_mathlib _ (theta_ker e)
  obtain ⟨i,hi⟩ := (BPos.adic e).exists_iso plusRaw j had
  refine ⟨i, fun x => ?_⟩
  rw [← BPos.inc_of,hi,hj]
  rfl

def plusIso : BPos p R ≃+* D :=
  exists_plusIso.choose

lemma plusIso_of (x : Ainf p R) :
    plusIso (BPos.of x) = plusOf x :=
  exists_plusIso.choose_spec x

@[expose] def generators : Set D :=
  plusRaw '' {a | I = Ideal.span {a}}

local notation "Loc" =>
  Localization (Submonoid.closure (generators : Set D))

scoped instance : CommRing (BDeRham R p) :=
  inferInstanceAs (CommRing Loc)

@[expose] def inc : D →+* BDeRham R p :=
  algebraMap D Loc

lemma inversion (e : Cyclo p R) : Inversion (plusOf (Ainf.ξ e)) inc := by
  let x := algebraMap W B (Ainf.mathlib (Ainf.ξ e))
  change Inversion (plusRaw x) (algebraMap D Loc)
  apply Inversion.closure generators
  · exact ⟨x,theta_ker e,rfl⟩
  · rintro _ ⟨a,ha,rfl⟩
    change I = Ideal.span {a} at ha
    apply map_dvd
    rw [← Ideal.mem_span_singleton,← ha,theta_ker e]
    exact Ideal.mem_span_singleton.mpr dvd_rfl

lemma plus_unique (i : BPos p R →+* D) (h : ∀ x, i (BPos.of x) = plusOf x) (y) :
    plusIso y = i y := by
  let e := FontaineBase.root p R
  refine BPos.ext e (i := plusIso.toRingHom) ?_ (fun _ => (plusIso_of _).trans (h _).symm) y
  change Whole (plusIso _)
  rw [plusIso_of]
  exact (adicOf_mathlib _ (theta_ker e)).whole

end BDModel

namespace BDModel

local notation "O" => integers ℂ_[p]

scoped instance : Fact ¬ IsUnit (p : O) :=
  ⟨fun h => (norm_p_integers_lt_one p _).ne (isUnit_iff_norm.mp h)⟩

scoped instance : IsAdicComplete (Ideal.span {(p : O)}) O :=
  (Whole.iff _).mp (PA.whole_int p _)

lemma exists_iso :
    ∃ i : BD p ≃+* BDeRham O p, ∀ x, i (BD.inc p x) = inc (plusIso x) := by
  let e := FontaineBase.root p O
  exact (BD.inversion (BDPlus.trait e)).exists_iso (inversion e)
    plusIso (by rw [BDPlus.ξ_def,plusIso_of])

def iso : BD p ≃+* BDeRham O p :=
  exists_iso.choose

lemma iso_inc (x : BDPlus p) : iso (BD.inc p x) = inc (plusIso x) :=
  exists_iso.choose_spec x

lemma unique (i : BD p →+* BDeRham O p) (h : ∀ x, i (BD.inc p x) = inc (plusIso x)) (y) :
    iso y = i y :=
  BD.ext (i := iso.toRingHom) (fun _ => (iso_inc _).trans (h _).symm) y

end BDModel

end

end OAI.NumberTheory.Transcendence.Deep
