module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Flask
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Formula
public import OAI.NumberTheory.Langlands.Period.Classic.Dictionary

/-!
# Constructing a beaker

Using the dictionary on the canonical period rings.
Closure (heavy imports); import only in other closures.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Build

open ArithmeticGeometry.Langlands
open Period Period.Classic _root_.OAI.NumberTheory.Langlands.Witt Filter Function
open scoped FF.Canonical Canonical
attribute [local instance] Sen.tateH0

variable (p : ℕ) [Fact p.Prime]

public abbrev act : Gp p →* (S p →ₐ[ℚ_[p]] S p) where
  toFun := S.act
  map_one' := AlgHom.ext fun x => (semi p).injective (((semi p).act 1 x).trans (one_smul _ _))
  map_mul' g h := AlgHom.ext fun x => (semi p).injective <| calc
    _ = (g*h) • _ := (semi p).act (g*h) x
    _ = g • h • S.embed p x := mul_smul g h _
    _ = _ := by rw [← (semi p).act, ← (semi p).act]; rfl

public abbrev flask : Flask p where
  S := S p
  inc := S.embed p
  φ := S.F p
  N := S.N p
  act := act p
  compare := S.compare p

public abbrev beaker := (flask p).fill

abbrev T := unitBall (Tilt p (Cp p))

abbrev recipe : Recipe (beaker p) where
  C := Cp p
  incl := algebraMap _ _
  T := T p
  val x := x.val.val
  ε := Tilt.eps p
  flat := Tilt.pFlat p
  ξ := Ainf.xi p
  Q := Q p
  F := Laurent.frob.toRingHom
  pd := integral p
  D := BdRPlus p
  θ := (BdRPlus.theta p).toRingHom
  t := BdRPlus.t p
  w := (deRham.map p).toRingHom
  inB := IsScalarTower.toAlgHom _ _ (BdR p)
  cris := crystalline p
  poly := .refl _

lemma ofW (a) : (recipe p).ofW a = BdRPlus.ofAinf p a := (dvr p).incl a

lemma deRham_ok : (recipe p).DeRham where
  iso := AddMonoidHomClass.isometry_of_norm (algebraMap (QpBar p) (Cp p)) (norm_algebraMap' _)
  dense := Cp.denseRange p
  inj _ _ e := Subtype.ext (Tilt.ext (congrFun e))
  sequences a := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨((dvr p).norm x.val).trans_le x.property, x.val.val_pow_p⟩
    · rintro ⟨ha,h⟩
      let x : Tilt p (Cp p) := ⟨a,h⟩
      exact ⟨⟨x, ((dvr p).norm x).symm.trans_le ha⟩, rfl⟩
  mul x y := (dvr p).mul x y
  add x y := (dvr p).add x y
  primitive := (dvr p).primitive
  flat := (semi p).flat
  ainf := by intro x y h; rw [ofW, ofW] at h; exact (dvr p).inj h
  sharp x := by rw [Recipe.teich, ofW]; exact (dvr p).sharp x
  integral a := by rw [ofW]; exact (dvr p).integral a
  kernel a := by rw [ofW]; exact (dvr p).kernel_int a
  scalar := ⟨algebraMap _ (AinfC p), fun z => (ofW p _).trans ((dvr p).scalar z)⟩
  adic := (dvr p).kernel
  approx := (dvr p).dense
  residue := (dvr p).dvr.surjective
  uniformizer := (dvr p).dvr.eq_zero_iff
  complete a ha := by
    obtain ⟨x,hx⟩ := (dvr p).dvr.prec (a := a) (ha _ _)
    refine ⟨x, hx, fun y hy => (dvr p).dvr.sep_sub fun n => ?_⟩
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (hy n) (hx n)
  denom := (dvr p).denom
  log := by rw [Recipe.teich, ofW]; exact (dvr p).t
  plus := rfl
  include_inj := (dvr p).injective
  frac x := by
    obtain ⟨⟨a,b,h⟩,e⟩ := IsLocalization.surj (nonZeroDivisors (BdRPlus p)) (S := BdR p) x
    exact ⟨a,b,mem_nonZeroDivisors_iff_ne_zero.mp h,e⟩
  t := rfl
  t_ne := (pd p).t_ne
  const z := ⟨_, (IsScalarTower.algebraMap_apply _ (BdRPlus p) (BdR p) z).symm,
    BdRPlus.theta_bar z⟩
  stable g := by rintro _ ⟨x,rfl⟩; exact ⟨_, (BdR.smul_plus g x).symm⟩
  galois g := by
    obtain ⟨h,e⟩ := (dvr p).galois g
    refine ⟨MulSemiringAction.toRingHom _ _ g, Tilt.mapInt p _ h,
      (isometry_smul (Cp p) g).continuous, Cp.smul_algebraMap p g, fun _ _ => rfl, fun a => ?_⟩
    rw [ofW, ofW]
    exact (BdR.smul_plus g _).trans (congrArg _ (e a))

-- Change of normalization in the definitions of the limits.

lemma power {A : Type} [CommRing A] [Algebra ℚ_[p] A] (n : ℕ) (x : A) :
    p ^ n * x = (p : ℚ_[p]) ^ n • x := by
  rw [Algebra.smul_def, map_pow, map_natCast]

lemma in_iff (x : Q p) (n : ℕ) :
    (∃ y ∈ (recipe p).pd, x = p ^ n * y) ↔ Bound (scale p n • x) := by
  have h := pow_ne_zero n (dvr p).p_ne
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [scale, power, inv_smul_smul₀ h]
    exact hy
  · intro hx
    exact ⟨scale p n • x,hx, by rw [power, scale, smul_inv_smul₀ h]⟩

lemma compatible (a : ℕ → Q p) : (recipe p).Compatible a ↔ Classic.Cauchy a :=
  ⟨fun ⟨h,H⟩ => ⟨h, fun n m e => (in_iff p _ n).mp (H n m e)⟩,
   fun ⟨h,H⟩ => ⟨h, fun n m e => (in_iff p _ n).mpr (H n m e)⟩⟩

lemma scaled {A : Type} [CommRing A] [Algebra ℚ_[p] A] (t x y : A) (n : ℕ) :
    (t ∣ x - p ^ n * y) ↔ t ∣ scale p n • x - y := by
  have h := pow_ne_zero n (dvr p).p_ne
  rw [← ((isUnit_iff_ne_zero.mpr h).map (algebraMap _ A)).dvd_mul_left
    (b := scale p n • x - y), ← Algebra.smul_def, smul_sub, scale, smul_inv_smul₀ h, power]

lemma limit (a : ℕ → Q p) (x : BdRPlus p) :
    (recipe p).Limit a x ↔ WeakLimit (fun n => deRham.map p (a n)) x := by
  refine forall_congr' fun d => forall_congr' fun h =>
    eventually_congr (Eventually.of_forall fun n => exists_congr fun y => ?_)
  rw [ofW, scaled]
  rfl

lemma dp_ok (x : Q p) (n : ℕ) :
    Ring.inverse (n.factorial : Q p) * x ^ n = dp x n := by
  let f := algebraMap ℚ_[p] (Q p)
  have h := (pd p).factorial n
  rw [← map_natCast f, dp]
  congr 1
  rw [← one_mul (f (n.factorial : ℚ_[p])⁻¹), ← Ring.inverse_mul_cancel _ ((isUnit_iff_ne_zero.mpr h).map f),
    mul_assoc, ← map_mul, mul_inv_cancel₀ h, map_one, mul_one]

lemma semistable_ok : (recipe p).Semistable where
  factorial n := by
    rw [← map_natCast (algebraMap ℚ_[p] (Q p))]
    exact (isUnit_iff_ne_zero.mpr ((pd p).factorial n)).map _
  pd R := by
    refine ((pd p).integral_pd R).trans (and_congr Iff.rfl (forall_congr' fun n => ?_))
    rw [dp_ok]
  frobenius := ⟨_, fun _ => rfl, (pd p).frob⟩
  stable _ := (pd p).stable
  completion a ha := by
    obtain ⟨x,y,hx,_⟩ := (pd p).limits ((compatible p a).mp ha)
    exact ⟨x,(limit p _ _).mpr hx, fun z hz => (pd p).unique ((limit p _ _).mp hz) hx⟩
  zero a ha := (limit p _ _).trans <| ((pd p).zero ((compatible p a).mp ha)).trans
    (forall_congr' fun _ => (in_iff p _ _).symm)
  contains := by
    obtain ⟨n,a,ha,h⟩ := (pd p).multiple
    refine ⟨a,(compatible p _).mpr ha,n,(limit p _ _).mpr ?_⟩
    rw [power]
    exact h
  crystalline R := by
    refine ((pd p).minimal R).trans (and_congr Iff.rfl (forall_congr' fun a => ?_))
    exact imp_congr (compatible p _).symm (forall_congr' fun _ =>
      imp_congr (limit p _ _).symm Iff.rfl)
  inj := (semi p).injective
  constants := (semi p).extend
  log := by
    obtain ⟨z,e,h⟩ := (semi p).X
    refine ⟨deRham.ratio p,z,?_,h,e⟩
    rw [Recipe.teich, ofW]
    change (p: BdRPlus p) * (deRham.ratio p) = _
    rw [← map_natCast (algebraMap ℚ_[p] _), ← Algebra.smul_def, deRham.ratio,
      smul_inv_smul₀ (dvr p).p_ne]
  φ a ha := by
    obtain ⟨x,y,hx,hy,c,h,h'⟩ := (pd p).limits ((compatible p _).mp ha)
    exact ⟨x,y,(limit p _ _).mpr hx,(limit p _ _).mpr hy,c,h,
      (congrArg _ ((semi p).F c)).trans (((semi p).extend _).trans h')⟩
  φX := (semi p).FX
  N _ := rfl
  action := (semi p).act

public theorem standard : Standard (beaker p) :=
  ⟨recipe p, deRham_ok p, semistable_ok p⟩

public theorem adequate : (flask p).Adequate where
  inc_injective := (semi p).injective
  inc := (restriction p).st
  phi := (restriction p).FS
  mon := (restriction p).N
  act := S.act_compare
  period X i hi x h := by
    obtain ⟨y,hy⟩ := (period_spaces X i hi).2.2 ⟨x,h⟩
    exact ⟨y.1,y.2,congrArg Subtype.val hy⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Build
