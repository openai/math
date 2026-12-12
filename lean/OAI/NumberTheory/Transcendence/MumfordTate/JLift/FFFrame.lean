module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFRaw
import OAI.NumberTheory.Transcendence.Deep.Gauss.Overfield

/-!
# Construct annulus and endpoint algebras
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
local notation "D" => Raw p

variable (p)

/-- Raw algebra completed in two norms (A) and one (L), endpoint maps. -/
structure Frame where
  R : Radius
  upper : R.r < 1
  lower : 1 < p * R.r
  large : 5 ≤ p → 2 < (p - 1 : ℝ) * R.r ∧ (p - 1 : ℝ) * R.r < 3
  A : Type
  L : Type
  [ringA : NormedCommRing A]
  [oneA : NormOneClass A]
  [algA : NormedAlgebra ℚ_[p] A]
  [ultraA : IsUltrametricDist A]
  [completeA : CompleteSpace A]
  [fieldL : NontriviallyNormedField L]
  [algL : NormedAlgebra ℚ_[p] L]
  [ultraL : IsUltrametricDist L]
  [completeL : CompleteSpace L]
  lo : A →ₐ[ℚ_[p]] L
  hi : A →ₐ[ℚ_[p]] L
  norm_A (x : A) : ‖x‖ = max ‖lo x‖ ‖hi x‖
  inc : D →ₐ[ℚ_[p]] A
  density : DenseRange inc
  val (x) : ‖lo (inc (Raw.inc x))‖ = R.valB x
  hi_inc (x) : hi (inc x) = lo (inc (Raw.φ x))
  denseFrac : Dense {x | ∃ a b, x = lo (inc a) / lo (inc b)}

namespace Frame

attribute [instance] ringA oneA algA ultraA completeA fieldL algL ultraL completeL

private lemma exists_radius : ∃ R : Radius, R.r < 1 ∧ 1 < p * R.r ∧
    (5 ≤ p → 2 < (p - 1 : ℝ) * R.r ∧ (p - 1 : ℝ) * R.r < 3) := by
  have hp := (primeFacts p).2
  by_cases h : 5 ≤ p
  · have h5 : (5 : ℝ) ≤ p := by exact_mod_cast h
    have hp' := sub_pos.mpr hp.1
    obtain ⟨r,hi,hl,hu⟩ := exists_irrational_btwn
      ((div_lt_div_iff_of_pos_right hp').mpr (by norm_num : (2 : ℝ) < 3))
    have hr := (div_pos (by norm_num) hp').trans hl
    have hr1 := hu.trans ((div_lt_one hp').mpr (by linarith))
    rw [div_lt_iff₀' hp'] at hl
    rw [lt_div_iff₀' hp'] at hu
    exact ⟨⟨r,hr,hi⟩,hr1,(by change 1 < p * r; linarith),fun _ => ⟨hl,hu⟩⟩
  obtain ⟨r,hi,hl,hu⟩ := exists_irrational_btwn hp.2.2
  exact ⟨⟨r,(inv_pos.mpr hp.2.1).trans hl,hi⟩,hu,
    (div_lt_iff₀' hp.2.1).mp (by rw [one_div]; exact hl),fun h' => (h h').elim⟩

variable {p}

/-- Scalars to endpoint field are isometric. -/
lemma norm_scalar_of_bounded {Y : Type*} [NormedField Y] (f : D →+* Y)
    (hf : ∀ x, ‖f (Raw.inc x)‖ ≤ 1) (hp : ‖(p : Y)‖ = (p : ℝ)⁻¹) (c : K) :
    ‖f (Raw.scalar c)‖ = ‖c‖ := by
  let g := f.comp Raw.scalar.toRingHom
  have le (x : K) (hx : ‖x‖ ≤ 1) : ‖g x‖ ≤ 1 := by
    change ‖f (Raw.scalar (⟨x,hx⟩ : W))‖ ≤ 1
    rw [Raw.scalar_int]; exact hf _
  have one (x : K) (hx : ‖x‖ = 1) : ‖g x‖ = 1 := by
    have hx' : ‖x⁻¹‖ = 1 := by rw [norm_inv,hx,inv_one]
    have ne : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ one_ne_zero)
    apply (le x hx.le).antisymm
    have := mul_le_of_le_one_right (norm_nonneg (g x)) (le _ hx'.le)
    rwa [← norm_mul, ← map_mul,mul_inv_cancel₀ ne,map_one,norm_one] at this
  change ‖g c‖ = ‖c‖
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨n,hn⟩ := unramNorm_unram p c hc
  have h0 := norm_ne_zero_iff.mpr hc
  have := one ((p : K)^n * c) (by rw [norm_mul,norm_zpow,norm_p,inv_zpow,← hn, inv_mul_cancel₀ h0])
  rw [map_mul,map_zpow₀,map_natCast,norm_mul,norm_zpow,hp,inv_zpow,← hn] at this
  exact by rwa [inv_mul_eq_iff_eq_mul₀ h0,mul_one] at this

variable (p) in
private lemma existsL (R : Radius) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : NormedAlgebra ℚ_[p] L)
    (_ : IsUltrametricDist L) (_ : CompleteSpace L) (f : D →ₐ[ℚ_[p]] L),
      (∀ x, ‖f (Raw.inc x)‖ = R.valB x) ∧ Dense {x | ∃ a b, x = f a / f b} := by
  let X := FractionRing B
  obtain ⟨L,fld,ult,comp,i,hi,hd⟩ := Gauss.exists_completion
    (Gauss.fracAbs (R.absB p) R.valB_ultra X) (Gauss.nonarch_fracAbs _ _ _)
    ⟨(algebraMap B X p)⁻¹, by
      rw [map_inv₀]
      erw [Gauss.fracAbs_algebraMap]
      change 1 < (R.valB (p:B))⁻¹
      rw [R.valB_p,inv_inv]
      exact (primeFacts p).2.1⟩
  let j := i.comp (algebraMap B X)
  have hj (x) : ‖j x‖ = R.valB x := (hi _).trans (Gauss.fracAbs_algebraMap ..)
  have hp : ‖(p : L)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast j,hj,R.valB_p]
  have hunit : IsUnit (j (den p)) := by
    rw [isUnit_iff_ne_zero, ← norm_ne_zero_iff, hj, den,R.valB_mul,R.valB_p,R.valB_teich,norm_piT]
    have := (primeFacts p).2.2.1
    positivity
  let f := Raw.lift j hunit
  have hf (x) : f (Raw.inc x) = j x := Raw.lift_inc _ _ _
  have hv (x) : ‖f (Raw.inc x)‖ = R.valB x := by rw [hf,hj]
  let := Gauss.normedAlgebra (f.comp (algebraMap ℚ_[p] D)) (fun a => by
    rw [RingHom.comp_apply, ← Raw.scalar.commutes,
      norm_scalar_of_bounded f (fun x => (hv x).trans_le (R.valB_le_one _)) hp,norm_algebraMap'])
  refine ⟨L,fld,inferInstance,ult,comp,{ f with commutes' := fun _ => rfl },hv,
    Dense.mono ?_ hd⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective B x
  exact ⟨Raw.inc a,Raw.inc b,by change _ = f _ / f _; rw [hf,hf,map_div₀]; rfl⟩

variable (p) in
lemma nonempty : Nonempty (Frame p) := by
  obtain ⟨R,u,l,g⟩ := exists_radius p
  obtain ⟨L,_,_,_,_,f,hf,hd⟩ := existsL p R
  have : IsUltrametricDist (L × L) := ⟨fun x y z => by
    rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,sup_sup_sup_comm]
    exact max_le_max (IsUltrametricDist.dist_triangle_max _ _ _)
      (IsUltrametricDist.dist_triangle_max _ _ _)⟩
  let j := f.prod (f.comp Raw.φ)
  let A := j.range.topologicalClosure
  let i := j.codRestrict A (fun x => subset_closure (j.mem_range_self x))
  refine ⟨{
    R := R
    upper := u
    lower := l
    large := g
    A := A
    oneA := ⟨show ‖(1 : L × L)‖ = 1 from norm_one⟩
    L := L
    ultraA := ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x:L × L) y z⟩
    completeA := j.range.isClosed_topologicalClosure.completeSpace_coe
    lo := (AlgHom.fst ..).comp A.val
    hi := (AlgHom.snd ..).comp A.val
    norm_A := fun _ => rfl
    inc := i
    density := ?_
    val := hf
    hi_inc := fun _ => rfl
    denseFrac := hd }⟩
  intro x
  apply closure_subtype.mpr
  refine closure_mono ?_ x.prop
  rintro _ ⟨a,rfl⟩
  exact ⟨_,Set.mem_range_self a,rfl⟩

/-! ### Basic properties and notation -/

variable (M : Frame p)

instance : Nontrivial M.A := ⟨⟨1,0,fun h => one_ne_zero (α:=M.L) (by
  simpa using congrArg M.lo h)⟩⟩
instance : CharZero M.A := (RingHom.charZero_iff (algebraMap ℚ_[p] M.A).injective).mp inferInstance
instance : CharZero M.L := (RingHom.charZero_iff (algebraMap ℚ_[p] M.L).injective).mp inferInstance

lemma norm_lo_le (x) : ‖M.lo x‖ ≤ ‖x‖ := by rw [norm_A]; exact le_max_left _ _
lemma norm_hi_le (x) : ‖M.hi x‖ ≤ ‖x‖ := by rw [norm_A]; exact le_max_right _ _

lemma continuous_lo : Continuous M.lo :=
  (AddMonoidHomClass.lipschitz_of_bound M.lo (C:=1) (fun x => by simpa using M.norm_lo_le x)).continuous
lemma continuous_hi : Continuous M.hi :=
  (AddMonoidHomClass.lipschitz_of_bound M.hi (C:=1) (fun x => by simpa using M.norm_hi_le x)).continuous

def of : B →+* M.A := M.inc.toRingHom.comp Raw.inc

lemma of_eq (x) : M.of x = M.inc (Raw.inc x) := by rfl

lemma hi_of (x) : M.hi (M.of x) = M.lo (M.of (Ainf.φ x)) := by
  rw [of_eq,of_eq,hi_inc,Raw.φ_inc]

lemma val_of (x) : ‖M.lo (M.of x)‖ = M.R.valB x := M.val x

lemma norm_of (x) : ‖M.of x‖ = M.R.valB x := by
  rw [norm_A,hi_of,val_of,val_of,max_eq_left (M.R.valB_φ_le x)]

lemma norm_of_le (x) : ‖M.of x‖ ≤ 1 := by rw [norm_of]; exact M.R.valB_le_one _

def scalar : K →ₐ[ℚ_[p]] M.A := M.inc.comp Raw.scalar

lemma scalar_eq (x) : M.scalar x = M.inc (Raw.scalar x) := by rfl

lemma scalar_int (x : W) : M.scalar x = M.of (Ainf.scalar p (algebraMap W O) x) := by
  rw [scalar_eq, Raw.scalar_int, of_eq]

lemma hi_scalar {g : GQp p} (hg : IsGeoFrob g p) (x) :
    M.hi (M.scalar x) = M.lo (M.scalar (g⁻¹ • x)) := by
  rw [scalar_eq, hi_inc, Raw.φ_scalar hg, scalar_eq]

lemma norm_lo_scalar (x) : ‖M.lo (M.scalar x)‖ = ‖x‖ :=
  norm_scalar_of_bounded (M.lo.comp M.inc).toRingHom
    (fun a => (M.val a).trans_le (M.R.valB_le_one _)) (norm_p p _) _

lemma norm_hi_scalar (x) : ‖M.hi (M.scalar x)‖ = ‖x‖ :=
  norm_scalar_of_bounded (M.hi.comp M.inc).toRingHom
    (fun a => (M.norm_hi_le _).trans (M.norm_of_le a)) (norm_p p _) _

lemma norm_scalar (x) : ‖M.scalar x‖ = ‖x‖ := by
  rw [norm_A,norm_lo_scalar,norm_hi_scalar,max_self]

/-! ### Monomials -/

def teich : F →*₀ M.A := M.inc.toMonoidWithZeroHom.comp Raw.teich

lemma teich_eq (a) : M.teich a = M.inc (Raw.teich a) := by rfl

lemma teich_emb (a) : M.teich (emb a) = M.of (Ainf.teich a) := by
  rw [teich_eq,Raw.teich_emb,of_eq]

lemma hi_teich (a) : M.hi (M.teich a) = M.lo (M.teich (a^p)) := by
  rw [teich_eq,hi_inc,Raw.φ_teich,teich_eq]

lemma norm_lo_teich (a) : ‖M.lo (M.teich a)‖ = ‖a‖ ^ M.R.r := by
  have h (x) : ‖M.lo (M.teich (emb x))‖ = ‖emb x‖ ^ M.R.r := by
    rw [teich_emb,val_of,M.R.valB_teich]
  obtain ⟨x,y,hy,e⟩ := IsFractionRing.div_surjective T a
  have ney := (map_ne_zero_iff _ emb_inj).mpr (nonZeroDivisors.ne_zero hy)
  apply mul_right_cancel₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr ney) M.R.r).ne'
  rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _),← norm_mul,← h y,
    ← norm_mul,← map_mul,← map_mul,← (div_eq_iff ney).mp e,h]

def mon (k : ℤ) (a : F) : M.A := M.inc (Raw.mon k a)

lemma mon_inc (k) (a) : M.mon k a = M.inc (Raw.mon k a) := by rfl

lemma mon_eq (k) (a) : M.mon k a = pc p k • M.teich a := by
  rw [mon_inc,Raw.mon_eq,map_smul,teich_eq]

lemma mon_mul (k l) (a b) : M.mon k a * M.mon l b = M.mon (k+l) (a*b) := by
  rw [mon_inc,mon_inc, ← map_mul,Raw.mon_mul,mon_inc]

lemma mon_one (k) : M.mon k 1 = algebraMap ℚ_[p] _ (pc p k) := by
  rw [mon_eq,map_one,Algebra.smul_def,mul_one]

lemma mon_zero (k) : M.mon k 0 = 0 := by rw [mon_eq,map_zero,smul_zero]

lemma mon_teich (a) : M.mon 0 a = M.teich a := by rw [mon_eq,pc_zero,one_smul]

lemma mon_unit (k) {a} (ha : a ≠ 0) : IsUnit (M.mon k a) := (Raw.mon_unit ha k).map M.inc

lemma hi_mon (k) (a) : M.hi (M.mon k a) = M.lo (M.mon k (a^p)) := by
  rw [mon_eq,mon_eq,map_smul,hi_teich,map_smul]

lemma lo_mon (k) (a) : M.lo (M.mon k a) = (p : M.L)^k * M.lo (M.teich a) := by
  rw [mon_eq,map_smul,Algebra.smul_def,pc_alg]

lemma norm_lo_mon (k) (a) : ‖M.lo (M.mon k a)‖ = (p : ℝ)⁻¹ ^ k * ‖a‖ ^ M.R.r := by
  rw [lo_mon,norm_mul,norm_zpow,norm_p,norm_lo_teich]

lemma norm_hi_mon (k) (a) : ‖M.hi (M.mon k a)‖ = (p : ℝ)⁻¹ ^ k * (‖a‖ ^ M.R.r)^p := by
  rw [hi_mon,norm_lo_mon,norm_pow, ← Real.rpow_natCast_mul (norm_nonneg _),
    ← Real.rpow_mul_natCast (norm_nonneg _), mul_comm (p : ℝ) M.R.r]

lemma hi_lo_mon (k) (a) :
    ‖M.hi (M.mon k a)‖ = ((p : ℝ)^k)^(p-1) * ‖M.lo (M.mon k a)‖^p := by
  have hp := primeFacts p
  rw [norm_hi_mon,norm_lo_mon,mul_pow,inv_zpow,← mul_assoc]
  congr 1
  have hn : (p : ℝ)^k ≠ 0 := zpow_ne_zero _ hp.2.2.1.ne'
  rw [inv_pow,pow_sub₀ _ hn hp.1.one_lt.le,pow_one,
    mul_comm _ ((p : ℝ)^k)⁻¹,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one]

lemma has_lo_mon (k) {a} (ha : a ≠ 0) : M.R.Has p ‖M.lo (M.mon k a)‖ k := by
  rw [norm_lo_mon]
  simpa only [add_zero] using (M.R.has_p_zpow p k).mul (M.R.has_teich ha)

lemma has_hi_mon (k) {a} (ha : a ≠ 0) : M.R.Has p ‖M.hi (M.mon k a)‖ k := by
  rw [hi_mon]; exact M.has_lo_mon k (pow_ne_zero _ ha)

lemma mon_expand (k) (a) (x) (N : ℕ) :
    M.mon k a * M.of x =
    (∑ i ∈ Finset.range N, M.mon (k+i) (a * emb (digit i x))) +
      M.mon k a * (p^N * M.of (tail^[N] x)) := by
  simp_rw [mon_inc,of_eq]
  rw [← map_mul, Raw.mon_expand k a x N, map_add,map_sum,map_mul,map_mul,map_pow,map_natCast]

lemma carry (a b) :
    ∃ c x, ‖c‖ = max ‖a‖ ‖b‖ ∧ M.teich a + M.teich b - M.teich (a+b)
      = M.mon 1 c * M.of x := by
  obtain ⟨c,x,hc,he⟩ := Raw.carry a b
  exact ⟨c,x,hc,by rw [teich_eq,teich_eq,teich_eq, ← map_add, ← map_sub, he,
    map_mul,mon_inc,of_eq]⟩

end Frame
end OAI.NumberTheory.Transcendence.FF.Construction
