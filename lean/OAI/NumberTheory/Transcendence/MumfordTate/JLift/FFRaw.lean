module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFDigit

/-!
# Raw algebra: invert p and Teichmüller of pi

Before normed completions we use this single localization and its operations.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Construction

open Arith.Local Deep
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]
local notation "T" => Tilt p O
local notation "B" => Ainf p O
local notation "F" => Flat p
local notation "K" => unram p
local notation "W" => integers K

lemma emb_piT_ne : emb (piT p) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_piT]; exact inv_ne_zero (primeFacts p).2.2.1.ne')

lemma piT_ne : piT p ≠ 0 := fun h => emb_piT_ne (p:=p) (by rw [h,map_zero])

variable (p) in
@[expose] def den : B := p * Ainf.teich (piT p)

variable (p) in
def Raw := Localization.Away (den p)
deriving CommRing

local notation "D" => Raw p

namespace Raw

def inc : B →+* D := algebraMap _ (Localization.Away _)

lemma unit_den : IsUnit (inc (den p)) := IsLocalization.Away.algebraMap_isUnit
  (S:=Localization.Away (den p)) _

lemma repr_den (x : D) : ∃ n : ℕ, ∃ a, x * inc (den p)^n = inc a :=
  IsLocalization.Away.surj (S:=Localization.Away (den p)) _ x

variable {Y : Type*} [CommRing Y]

def lift (f : B →+* Y) (hf : IsUnit (f (den p))) : D →+* Y :=
  IsLocalization.Away.lift (S:=Localization.Away (den p)) _ hf

lemma lift_inc (f : B →+* Y) (hf) (x) : lift f hf (inc x) = f x :=
  IsLocalization.Away.lift_eq (S:=Localization.Away (den p)) _ hf x

lemma ext {f g : D →+* Y} (h : ∀ a, f (inc a) = g (inc a)) (x) : f x = g x := by
  obtain ⟨n,a,ha⟩ := repr_den x
  apply ((unit_den.map f).pow n).mul_left_inj.mp
  rw [← map_pow,← map_mul,ha,h, ← ha,map_mul,map_pow,map_pow,h]

lemma unit_pair : IsUnit (p : D) ∧ IsUnit (inc (Ainf.teich (piT p))) := by
  have h := unit_den (p:=p)
  rwa [den,map_mul,map_natCast, IsUnit.mul_iff] at h

lemma unit_teich {a : T} (ha : a ≠ 0) : IsUnit (inc (Ainf.teich a)) := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (norm_pos_iff.mpr ((map_ne_zero_iff _ emb_inj).mpr ha)) (primeFacts p).2.2.2
  have h : a ∣ (piT p)^n := dvd_emb.mpr (by rw [map_pow,norm_pow,norm_piT]; exact hn.le)
  have hd := map_dvd inc (map_dvd Ainf.teich h)
  rw [map_pow,map_pow] at hd
  exact isUnit_of_dvd_unit hd (unit_pair.2.pow n)

private lemma teich_ex : ∃ f : F →*₀ D, ∀ a, f (emb a) = inc (Ainf.teich a) := by
  let g := inc (p:=p) |>.toMonoidHom.comp Ainf.teich
  have hg (x : nonZeroDivisors T) : IsUnit (g x) := unit_teich (nonZeroDivisors.ne_zero x.prop)
  let l := IsLocalization.toLocalizationMap (nonZeroDivisors T) F
  have he (a) : l.lift hg (emb a) = inc (Ainf.teich a) := l.lift_eq hg a
  exact ⟨{l.lift hg with
    map_zero' := by
      change l.lift hg 0 = _; rw [← map_zero emb,he,teich_zero,map_zero] }, he⟩

def teich : F →*₀ D := teich_ex.choose

lemma teich_emb (a : T) : teich (emb a) = inc (Ainf.teich a) := teich_ex.choose_spec a

/-! ### Unramified scalars -/

private lemma scalar_ex :
    ∃ f : K →+* D, ∀ a : W, f a = inc (Ainf.scalar p (algebraMap W O) a) := by
  let g := inc.comp (Ainf.scalar p (algebraMap W O))
  have h : IsUnit (g p) := by rw [map_natCast]; exact unit_pair.1
  exact ⟨(PA.inversion_int p K).lift g h,(PA.inversion_int p K).lift_of g h⟩

@[no_expose] instance : Algebra ℚ_[p] D :=
  (scalar_ex.choose.comp (algebraMap ℚ_[p] K)).toAlgebra

def scalar : K →ₐ[ℚ_[p]] D :=
  { scalar_ex.choose with commutes' := fun _ => rfl }

lemma scalar_int (a : W) :
    scalar a = inc (Ainf.scalar p (algebraMap W O) a) := scalar_ex.choose_spec a

/-! ### Frobenius -/

private lemma φ_ex : ∃ f : D →ₐ[ℚ_[p]] D,
    (∀ a, f (inc a) = inc (Ainf.φ a)) ∧
    ∀ {g : GQp p}, IsGeoFrob g p → ∀ a : K, f (scalar a) = scalar (g⁻¹ • a) := by
  have h : IsUnit ((inc.comp Ainf.φ.toRingHom) (den p)) := by
    change IsUnit (inc (Ainf.φ (den p)))
    rw [den,map_mul,map_natCast,Ainf.φ_teich,map_mul,map_natCast,map_pow]
    exact unit_pair.1.mul (unit_pair.2.pow p)
  let f := lift _ h
  have hf (a) : f (inc a) = inc (Ainf.φ a) := lift_inc _ h _
  have hu {g : GQp p} (hg : IsGeoFrob g p) (a : K) :
      f (scalar a) = scalar (g⁻¹ • a) := by
    refine PA.unram_ext (f:=f.comp scalar.toRingHom)
      (g:=scalar.toRingHom.comp (MulSemiringAction.toRingHom (GQp p) K g⁻¹)) (fun b => ?_) a
    let σ := MulSemiringAction.toRingHom (GQp p) W g⁻¹
    let i := algebraMap W O
    change f (scalar b) = scalar (σ b)
    have h (c : W) : (p : O) ∣ i c ^ p - (i.comp σ) c := by
      rw [RingHom.comp_apply, ← map_pow, ← map_sub, ← map_natCast i]
      exact map_dvd i (dvd_sub_comm.mp (hg.dvd_unram c))
    rw [scalar_int, scalar_int,hf,Ainf.φ_scalar p h,Ainf.scalar_pre]
  have comm (a) : f (algebraMap ℚ_[p] D a) = algebraMap ℚ_[p] D a := by
    obtain ⟨g,hg⟩ := exists_geoFrob p
    rw [← scalar.commutes,hu hg]
    congr 1
    exact Subtype.ext (g⁻¹.commutes a)
  exact ⟨{ f with commutes' := comm }, hf, hu⟩

def φ : D →ₐ[ℚ_[p]] D := φ_ex.choose

lemma φ_inc (a : B) : φ (inc a) = inc (Ainf.φ a) := φ_ex.choose_spec.1 _

lemma φ_scalar {g : GQp p} (hg : IsGeoFrob g p) (a : K) :
    φ (scalar a) = scalar (g⁻¹ • a) := φ_ex.choose_spec.2 hg _

lemma φ_teich (a : F) : φ (teich a) = teich (a^p) := by
  have he (b : T) : φ (teich (emb b)) = teich (emb b ^ p) := by
    rw [teich_emb,φ_inc,Ainf.φ_teich, map_pow, map_pow, teich_emb]
  obtain ⟨x,y,hy,hxy⟩ := IsFractionRing.div_surjective T a
  have hy' := (map_ne_zero_iff _ emb_inj).mpr (nonZeroDivisors.ne_zero hy)
  apply (((isUnit_iff_ne_zero.mpr hy').pow p).map teich).mul_left_inj.mp
  rw [← map_mul teich (a^p), ← mul_pow, ← he y, ← map_mul, ← map_mul,
    ← (div_eq_iff hy').mp hxy, he]

/-! ### Galois -/

def act (g : GQp p) : D →+* D :=
  lift (inc.comp (actB g)) (by
    rw [den,RingHom.comp_apply,map_mul,map_natCast,actB_teich,map_mul,map_natCast]
    refine unit_pair.1.mul (unit_teich ?_)
    intro h
    have := norm_actTilt g (piT p)
    rw [h,map_zero,norm_zero] at this
    exact emb_piT_ne (norm_eq_zero.mp this.symm))

lemma act_inc (g : GQp p) (a) : act g (inc a) = inc (actB g a) := lift_inc _ _ _

lemma act_one (x : D) : act 1 x = x :=
  ext (g:=RingHom.id _) (fun a => by rw [act_inc,actB_one];rfl) x

lemma act_mul (g h : GQp p) (x) : act (g*h) x = act g (act h x) :=
  ext (g:=(act g).comp (act h))
    (fun a => by rw [RingHom.comp_apply,act_inc,actB_mul,act_inc,act_inc]) x

lemma φ_act (g : GQp p) (x) : φ (act g x) = act g (φ x) :=
  ext (f:=φ.toRingHom.comp (act g)) (g:=(act g).comp φ.toRingHom)
    (fun a => by
      change φ (act g (inc a)) = act g (φ (inc a))
      rw [act_inc,φ_inc,φ_actB,φ_inc,act_inc]) x

end Raw

/-! ### Monomials -/

variable (p) in
def pc (k : ℤ) : ℚ_[p] := (p : ℚ_[p]) ^ k

variable (p) in
lemma pc_val (k) : pc p k = (p : ℚ_[p]) ^ k := by rfl

lemma pc_ne (k) : pc p k ≠ 0 :=
  zpow_ne_zero _ (Nat.cast_ne_zero.mpr (primeFacts p).1.ne_zero)

lemma pc_add (k l) : pc p (k+l) = pc p k * pc p l :=
  zpow_add₀ (Nat.cast_ne_zero.mpr (primeFacts p).1.ne_zero) _ _

@[simp] lemma pc_zero : pc p 0 = 1 := zpow_zero _

lemma pc_neg (k) : pc p (-k) = (pc p k)⁻¹ := zpow_neg ..

lemma norm_pc (k) : ‖pc p k‖ = (p : ℝ)⁻¹ ^ k := by rw [pc_val,norm_zpow,norm_p]

lemma pc_nat (n : ℕ) : pc p n = (p : ℚ_[p]) ^ n := zpow_natCast ..

lemma pc_alg (Y : Type*) [Field Y] [Algebra ℚ_[p] Y] (k) :
    algebraMap ℚ_[p] Y (pc p k) = (p : Y) ^ k := by rw [pc_val,map_zpow₀,map_natCast]

namespace Raw

def mon (k : ℤ) (a : F) : D := pc p k • teich a

lemma mon_eq (k) (a : F) : mon k a = pc p k • teich a := by rfl

lemma mon_mul (k l) (a b : F) : mon k a * mon l b = mon (k+l) (a*b) := by
  rw [mon,mon,mon,pc_add,map_mul,smul_mul_smul_comm]

lemma mon_teich (a : F) : mon 0 a = teich a := by simp [mon]

lemma mon_inv {a : F} (ha : a ≠ 0) (k) : mon k a * mon (-k) a⁻¹ = 1 := by
  rw [mon_mul,mul_inv_cancel₀ ha,add_neg_cancel,mon_teich,map_one]

lemma mon_unit {a : F} (ha : a ≠ 0) (k) : IsUnit (mon k a) :=
  isUnit_of_dvd_one ⟨_,(mon_inv ha k).symm⟩

lemma pc_smul_mon (l k) (a : F) : pc p l • mon k a = mon (l+k) a := by
  rw [mon,mon,pc_add,mul_smul]

lemma mon_nat (n : ℕ) (a : F) : mon n a = p^n * teich a := by
  rw [mon,Algebra.smul_def,pc_nat,map_pow,map_natCast]

lemma φ_mon (k) (a : F) : φ (mon k a) = mon k (a^p) := by
  rw [mon,map_smul,φ_teich,mon]

lemma mon_repr (z : D) : ∃ k a x, z = mon k a * inc x := by
  obtain ⟨n,x,h⟩ := repr_den z
  let b := (emb (piT p)) ^ n
  have hb : b ≠ 0 := pow_ne_zero _ emb_piT_ne
  have e : mon n b = inc (den p) ^ n := by
    rw [mon_nat,den,map_mul,map_natCast,mul_pow]
    unfold b
    rw [map_pow,teich_emb]
  exact ⟨-(n : ℤ),b⁻¹,x,by rw [mul_comm,← h,← e,mul_assoc,mon_inv hb,mul_one]⟩

lemma mon_expand (k) (a : F) (x : B) (N : ℕ) :
    mon k a * inc x =
    (∑ i ∈ Finset.range N, mon (k+i) (a * emb (digit i x))) +
      mon k a * (p^N * inc (tail^[N] x)) := by
  conv_lhs => rw [expand x N,map_add,map_sum,mul_add,Finset.mul_sum,map_mul,map_pow,map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mon_mul,mon_nat,teich_emb,map_mul,map_pow,map_natCast]

/-- Carry: one p-step and integral tail after scaling. -/
lemma carry (a b : F) :
    ∃ c x, ‖c‖ = max ‖a‖ ‖b‖ ∧ teich a + teich b - teich (a+b) = mon 1 c * inc x := by
  obtain ⟨c,hc⟩ : ∃ c : F, ‖c‖ = max ‖a‖ ‖b‖ := by
    rcases max_choice ‖a‖ ‖b‖ with h|h <;> exact ⟨_,h.symm⟩
  have f (y : F) (hy : ‖y‖ ≤ ‖c‖) : ∃ t, y = c * emb t := by
    by_cases h : c = 0
    · rw [h, norm_zero,norm_le_zero_iff] at hy; exact ⟨0,by simp [hy]⟩
    obtain ⟨t,ht⟩ := integral (x:=y/c) (by rwa [norm_div,div_le_one (norm_pos_iff.mpr h)])
    exact ⟨t, by rw [ht,mul_div_cancel₀ _ h]⟩
  obtain ⟨u,rfl⟩ := f a (hc ▸ le_max_left ..)
  obtain ⟨v,rfl⟩ := f b (hc ▸ le_max_right ..)
  obtain ⟨x,hx⟩ := Ainf.red_eq.mp
    (show Ainf.red (Ainf.teich u + Ainf.teich v) = Ainf.red (Ainf.teich (u+v)) by simp [Ainf.red_teich])
  refine ⟨c,x,hc,?_⟩
  rw [← mul_add, ← map_add emb,map_mul,map_mul,map_mul,teich_emb,teich_emb,teich_emb,
    ← mul_add,← mul_sub,← map_add,← map_sub,hx,map_mul,map_natCast, ← mul_assoc,
    ← Int.natCast_one,mon_nat 1,pow_one,mul_comm _ (p:D)]

end Raw
end OAI.NumberTheory.Transcendence.FF.Construction
