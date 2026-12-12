module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Invert
public import OAI.NumberTheory.Transcendence.Arith.Local.Action

import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Smooth.AdicCompletion

public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# The positive de Rham ring over Cp

`BDPlus p` is a complete DVR with residue θ to Cp.
Qpbar scalars by formal étale lifting. Galois action.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

open Arith.Local

namespace Whole

variable {K L R S : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L]
  [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] {r : R}

lemma ext_sep (h : Whole r) {i j : L →ₐ[K] R} (he : ∀ a, r ∣ i a - j a) :
    i = j := by
  let := Algebra.FormallyEtale.of_isSeparable K L
  apply Algebra.FormallyUnramified.ext_of_iInf (Ideal.span {r})
  · apply le_bot_iff.mp
    intro x hx
    exact h.sep (fun n => by
      rw [Submodule.mem_iInf] at hx
      have := hx n
      rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at this)
  · intro a
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (he a))

lemma lift_sep (h : Whole r) (f : R →ₐ[K] S) (ker : ∀ x, f x = 0 ↔ r ∣ x)
    (surj : Function.Surjective f) (g : L →ₐ[K] S) :
    ∃ i : L →ₐ[K] R, ∀ x, f (i x) = g x := by
  let := Algebra.FormallyEtale.of_isSeparable K L
  have ke : RingHom.ker f = Ideal.span {r} := by
    ext x; rw [RingHom.mem_ker,ker,Ideal.mem_span_singleton]
  have : IsAdicComplete (RingHom.ker f) R := by rw [ke,← Whole.iff]; exact h
  obtain ⟨i,hi⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    ((Ideal.quotientKerAlgEquivOfSurjective surj).symm.toAlgHom.comp g)
  refine ⟨i, fun x => ?_⟩
  have hi' : Ideal.Quotient.mk _ (i x) =
      (Ideal.quotientKerAlgEquivOfSurjective surj).symm (g x) :=
    DFunLike.congr_fun hi x
  rw [← Ideal.quotientKerAlgEquivOfSurjective_mk surj,hi',AlgEquiv.apply_symm_apply]

end Whole

/-- A complete DVR presented by residue and parameter. -/
structure Trait {R k : Type*} [CommRing R] [Field k] (r : R) (f : R →+* k) : Prop where
  whole : Whole r
  regular : IsRegular r
  ker : ∀ x, f x = 0 ↔ r ∣ x
  surj : Function.Surjective f

namespace Trait

variable {R k : Type*} [CommRing R] [Field k] {r : R} {f : R →+* k}

lemma isUnit (t : Trait r f) (x : R) : IsUnit x ↔ f x ≠ 0 := by
  refine ⟨fun h => (h.map f).ne_zero, fun h => ?_⟩
  obtain ⟨a,ha⟩ := t.surj (f x)⁻¹
  have hu : IsUnit (x*a) := t.whole.unit ((t.ker _).mp (by
    rw [map_sub,map_mul,map_one,ha,mul_inv_cancel₀ h,sub_self]))
  exact isUnit_of_mul_isUnit_left hu

lemma prime (t : Trait r f) : Prime r := by
  let := f.domain_nontrivial
  refine ⟨t.regular.ne_zero, fun h => (t.isUnit r).mp h ((t.ker r).mpr dvd_rfl), ?_⟩
  intro a b
  rw [← t.ker,← t.ker,← t.ker,map_mul]
  exact mul_eq_zero.mp

lemma factor (t : Trait r f) {x : R} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : Rˣ), x = r^n * (u : R) := by
  classical
  have hw : ∃ n : ℕ, ¬ r^(n+1) ∣ x := by
    by_contra! h
    exact hx (t.whole.sep fun n => (pow_dvd_pow _ (Nat.le_succ _)).trans (h n))
  have hd : r^Nat.find hw ∣ x := by
    cases he : Nat.find hw with
    | zero => simp
    | succ m => exact not_not.mp (Nat.find_min hw (show m < _ by omega))
  obtain ⟨u,hu⟩ := hd
  have hi : IsUnit u := (t.isUnit u).mpr (fun hz => Nat.find_spec hw
    (by rw [pow_succ]; exact (mul_dvd_mul_left _ ((t.ker u).mp hz)).trans (dvd_of_eq hu.symm)))
  exact ⟨_, hi.unit, hu⟩

lemma domain (t : Trait r f) : IsDomain R := by
  let := f.domain_nontrivial
  have : NoZeroDivisors R := ⟨by
    intro x y h
    refine or_iff_not_imp_left.mpr fun hx => ?_
    obtain ⟨n,u,rfl⟩ := t.factor hx
    exact ((t.regular.pow n).mul u.isUnit.isRegular).left (h.trans (mul_zero _).symm)⟩
  exact NoZeroDivisors.to_isDomain _

lemma dvr [IsDomain R] (t : Trait r f) : IsDiscreteValuationRing R := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  exact ⟨r,t.prime.irreducible, fun hx => by
    obtain ⟨n,u,h⟩ := t.factor hx; exact ⟨n,u,h.symm⟩⟩

end Trait

/-! Integer rings of normed p-adic fields. -/

variable {p : ℕ} [Fact p.Prime]

namespace PA

variable (p) (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

lemma reg_int : IsRegular (p : integers K) := by
  have := Arith.Local.charZero p K
  exact IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero)

open Filter Topology

lemma inversion_int : Inversion (p : integers K) (algebraMap (integers K) K) where
  unit := by rw [map_natCast]; exact qp_unit p K
  clear x := by
    have ht : Tendsto (fun n : ℕ => ‖(p : K)‖^n * ‖x‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt_one p K)).mul_const ‖x‖
    obtain ⟨n,hn⟩ := (ht.eventually (ge_mem_nhds zero_lt_one)).exists
    exact ⟨n, ⟨(p : K)^n*x, mem_integers.mpr (by rw [norm_mul,norm_pow]; exact hn)⟩,
      by rw [map_natCast]; rfl⟩
  reflect h := ⟨0, by rw [Subtype.ext h]⟩

lemma whole_int [CompleteSpace K] : Whole (p : integers K) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_integers_lt_one p K)
  constructor
  · intro x hx
    apply norm_le_zero_iff.mp
    exact ge_of_tendsto' ht fun n => by rw [← norm_pow]; exact dvd_iff_norm_le.mp (hx n)
  · intro a ha
    have hc : CauchySeq a := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
      refine ⟨n, fun i hi j hj => ?_⟩
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (by
        rw [← norm_pow]
        exact dvd_iff_norm_le.mp (tri (chain a ha hi) (rev (chain a ha hj)))) hn
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨x, fun n => dvd_iff_norm_le.mpr
      (le_of_tendsto (hx.sub_const (a n)).norm
        ((eventually_ge_atTop n).mono fun _ hm => dvd_iff_norm_le.mp (chain a ha hm)))⟩

omit [IsUltrametricDist K] in
lemma cyclo_field [IsAlgClosed K] : Nonempty (Cyclo p K) := by
  have hp := Fact.out (p:=p.Prime)
  have := Arith.Local.charZero p K
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K p
  choose g hg using fun x : K => IsAlgClosed.exists_pow_nat_eq x hp.pos
  exact ⟨⟨(fun | 0 => 1 | n+1 => g^[n] ζ), rfl,
    (by rintro (_|n); exact hζ.pow_eq_one
        change (g^[n+1] ζ)^p = _
        rw [Function.iterate_succ_apply',hg]),
    hζ.geom_sum_eq_zero hp.one_lt⟩⟩

end PA

namespace Cyclo

section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def integral (e : Cyclo p K) : Cyclo p (integers K) where
  z n := ⟨e.z n, mem_integers.mpr (le_of_pow_le_pow_left₀
    (pow_ne_zero n (Fact.out (p:=p.Prime)).ne_zero)
    zero_le_one (by rw [← norm_pow,e.pow_root,norm_one,one_pow]))⟩
  start := Subtype.ext e.start
  compat n := Subtype.ext (e.compat n)
  primitive := by
    apply Subtype.ext
    change algebraMap (integers K) K _ = 0
    rw [map_sum]
    simp only [map_pow]
    exact e.primitive

lemma integral_z (e : Cyclo p K) (n) : (e.integral.z n : K) = e.z n := by rfl

end

end Cyclo

instance (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [IsAlgClosed K] :
    FontaineBase p (integers K) where
  regular := PA.reg_int p K
  cyclo := ⟨(PA.cyclo_field p K).some.integral⟩
  surj x := by
    have hp := Fact.out (p:=p.Prime)
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) hp.pos
    have ym : y ∈ integers K := mem_integers.mpr (le_of_pow_le_pow_left₀ hp.ne_zero
      zero_le_one (by rw [← norm_pow,hy,one_pow]; exact norm_coe_le_one x))
    have he : x = (⟨y,ym⟩ : integers K)^p := Subtype.ext hy.symm
    exact ⟨⟨y,ym⟩, by rw [he,sub_self]; exact dvd_zero _⟩
  closed x n hx := dvd_iff_norm_le.mpr <|
    le_of_pow_le_pow_left₀ (pow_ne_zero n (Fact.out (p:=p.Prime)).ne_zero) (norm_nonneg _)
      (by rw [← norm_pow,← norm_pow]; exact dvd_iff_norm_le.mp hx)

abbrev BDPlus (p : ℕ) [Fact p.Prime] := BPos p (integers ℂ_[p])

namespace PA

variable (p) (K : Type*) [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

local notation "O" => integers K

def fieldUn : PadicFinish p O →+* K :=
  (algebraMap O K).comp (PadicFinish.un (whole_int p K))

lemma fieldUn_of (x : O) : fieldUn p K (PadicFinish.of p O x) = (x : K) := by
  rw [fieldUn,RingHom.comp_apply,PadicFinish.un_of]
  rfl

lemma inversion_fieldUn : Inversion (p : PadicFinish p O) (fieldUn p K) where
  unit := by rw [map_natCast]; exact qp_unit p K
  clear x := by
    obtain ⟨n,a,h⟩ := (inversion_int p K).clear x
    rw [map_natCast] at h
    exact ⟨n,PadicFinish.of p O a, by rw [fieldUn_of,map_natCast]; exact h⟩
  reflect := by
    intro a b h
    have he : PadicFinish.un (whole_int p K) a = PadicFinish.un (whole_int p K) b :=
      Subtype.ext h
    have := congrArg (PadicFinish.of p O) he
    rw [PadicFinish.of_un,PadicFinish.of_un] at this
    exact ⟨0, by rw [this]⟩

private lemma exists_fieldIso :
    ∃ e : Invert p (PadicFinish p O) ≃ₐ[ℚ_[p]] K,
      ∀ x, e (Invert.of p _ x) = fieldUn p K x := by
  let f := Invert.lift (fieldUn p K) (qp_unit p K)
  have hf x : f (Invert.of p _ x) = fieldUn p K x := Invert.lift_of _ _ _
  have hb : Function.Bijective f := (Invert.inversion p _).map_bijective
    (inversion_fieldUn p K) f (RingHom.id _) Function.bijective_id rfl hf
  have hc := Invert.qp_ext f (fun a => by
    rw [hf,fieldUn,RingHom.comp_apply,(whole_int p K).map_zp]
    exact coe_algebraMap_zp_integers p _)
  let g : Invert p (PadicFinish p O) →ₐ[ℚ_[p]] K := { f with commutes' := hc }
  exact ⟨AlgEquiv.ofBijective g hb, hf⟩

def fieldIso : Invert p (PadicFinish p O) ≃ₐ[ℚ_[p]] K :=
  (exists_fieldIso p K).choose

lemma fieldIso_of (x) : fieldIso p K (Invert.of p _ x) = fieldUn p K x :=
  (exists_fieldIso p K).choose_spec x

lemma fieldIso_of_of (x : O) :
    fieldIso p K (Invert.of p _ (PadicFinish.of p O x)) = (x : K) := by
  rw [fieldIso_of,fieldUn_of]

end PA

lemma PA.fieldIso_map {K L : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    (f : integers K →+* integers L) (g : K →+* L)
    (h : ∀ a : integers K, (f a : L) = g a) (x) :
    fieldIso p L (Invert.map p (PadicFinish.map p f) x) = g (fieldIso p K x) := by
  refine Invert.ext (f := (fieldIso p L).toAlgHom.toRingHom.comp (Invert.map p _))
    (g := g.comp (fieldIso p K).toAlgHom.toRingHom) ?_ x
  intro y
  change fieldIso p L (Invert.map p _ _) = g (fieldIso p K _)
  rw [← PadicFinish.of_un (whole_int p K) y,Invert.map_of,
    PadicFinish.map_of,fieldIso_of_of,fieldIso_of_of,h]

namespace BDPlus

local notation "O" => integers ℂ_[p]

def ξ (e : Cyclo p O) : BDPlus p :=
  BPos.of (Ainf.ξ e)

lemma ξ_def (e : Cyclo p O) : ξ e = BPos.of (Ainf.ξ e) := by rfl

private def thetaQ (p : ℕ) [Fact p.Prime] : BDPlus p →ₐ[ℚ_[p]] ℂ_[p] :=
  (PA.fieldIso p ℂ_[p]).toAlgHom.comp BPos.theta

private lemma traitQ (e : Cyclo p O) : Trait (ξ e) (thetaQ p).toRingHom where
  whole := BPos.ξ_whole e
  regular := BPos.ξ_regular e
  ker x := by
    change PA.fieldIso p ℂ_[p] (BPos.theta x) = 0 ↔ _
    rw [map_eq_zero_iff _ (PA.fieldIso p ℂ_[p]).injective,BPos.theta_zero e,ξ_def]
  surj y := by
    obtain ⟨a,rfl⟩ := (PA.fieldIso p ℂ_[p]).surjective y
    obtain ⟨x,rfl⟩ := BPos.theta_surj a
    exact ⟨x,rfl⟩

variable (p) in
private lemma exists_alg :
    ∃ i : Qpbar p →ₐ[ℚ_[p]] BDPlus p,
      ∀ x, thetaQ p (i x) = algebraMap (Qpbar p) ℂ_[p] x := by
  have t := traitQ (FontaineBase.root p O)
  exact t.whole.lift_sep (thetaQ p) t.ker t.surj
    (IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p])

variable (p) in
def liftAlg : Qpbar p →ₐ[ℚ_[p]] BDPlus p :=
  (exists_alg p).choose

instance : Algebra (Qpbar p) (BDPlus p) :=
  (liftAlg p).toRingHom.toAlgebra

instance : IsScalarTower ℚ_[p] (Qpbar p) (BDPlus p) :=
  IsScalarTower.of_algebraMap_eq fun x => ((liftAlg p).commutes x).symm

variable (p) in
def θ : BDPlus p →ₐ[Qpbar p] ℂ_[p] where
  __ := thetaQ p
  commutes' x := (exists_alg p).choose_spec x

lemma θ_def (x : BDPlus p) :
    θ p x = PA.fieldIso p ℂ_[p] (BPos.theta x) := by rfl

lemma θ_of (x : Ainf p O) :
    θ p (BPos.of x) = (Ainf.full (PA.whole_int p ℂ_[p]) x : ℂ_[p]) := by
  rw [θ_def,BPos.theta_of,← Ainf.of_full (PA.whole_int p ℂ_[p]),PA.fieldIso_of_of]

lemma trait (e : Cyclo p O) : Trait (ξ e) (θ p).toRingHom := by
  exact traitQ e

variable (p) in
lemma θ_surj : Function.Surjective (θ p) :=
  (trait (FontaineBase.root p O)).surj

lemma θ_zero (e : Cyclo p O) (x) : θ p x = 0 ↔ ξ e ∣ x :=
  (trait e).ker x

lemma isUnit (x : BDPlus p) : IsUnit x ↔ θ p x ≠ 0 :=
  (trait (FontaineBase.root p O)).isUnit x

instance : IsDomain (BDPlus p) := (trait (FontaineBase.root p O)).domain
instance : IsDiscreteValuationRing (BDPlus p) := (trait (FontaineBase.root p O)).dvr

end BDPlus

def galInt (g : GQp p) : integers ℂ_[p] →+* integers ℂ_[p] :=
  MulSemiringAction.toRingHom _ _ g

lemma galInt_def (g : GQp p) : galInt g = MulSemiringAction.toRingHom _ _ g := by rfl

lemma galInt_apply (g : GQp p) (a) : galInt g a = g • a := by rfl

lemma galInt_coe (g : GQp p) (a : integers ℂ_[p]) :
    (galInt g a : ℂ_[p]) = g • (a : ℂ_[p]) := by rfl

lemma galInt_one : galInt (1 : GQp p) = RingHom.id _ :=
  RingHom.ext (fun _ => by rw [galInt_apply,one_smul,RingHom.id_apply])

lemma galInt_mul (g h : GQp p) : galInt (g*h) = (galInt g).comp (galInt h) :=
  RingHom.ext (fun _ => by rw [RingHom.comp_apply,galInt_apply,mul_smul,galInt_apply,galInt_apply])

namespace BDPlus

local notation "O" => integers ℂ_[p]

def act (g : GQp p) : BDPlus p ≃ₐ[ℚ_[p]] BDPlus p where
  __ := BPos.map p (galInt g)
  invFun := BPos.map p (galInt g⁻¹)
  left_inv x := by
    change BPos.map p _ (BPos.map p _ _) = _
    rw [← BPos.map_comp,← galInt_mul,inv_mul_cancel,galInt_one,BPos.map_id]
  right_inv x := by
    change BPos.map p _ (BPos.map p _ _) = _
    rw [← BPos.map_comp,← galInt_mul,mul_inv_cancel,galInt_one,BPos.map_id]

lemma act_def (g : GQp p) (x) : act g x = BPos.map p (galInt g) x := by rfl

lemma act_mul (g h : GQp p) (x) : act (g*h) x = act g (act h x) := by
  rw [act_def,act_def,act_def,galInt_mul,BPos.map_comp]

lemma act_one (x : BDPlus p) : act (1 : GQp p) x = x := by
  rw [act_def,galInt_one,BPos.map_id]

lemma act_inv (g : GQp p) : act g⁻¹ = (act g).symm :=
  AlgEquiv.ext (fun _ => by rfl)

lemma act_ξ (g : GQp p) (e : Cyclo p O) :
    act g (ξ e) = ξ (e.map (galInt g)) := by
  rw [act_def,ξ_def,BPos.map_of_ξ,ξ_def]

lemma act_fil (g : GQp p) (n) (x) :
    act g x ∈ BPos.fil p O n ↔ x ∈ BPos.fil p O n := by
  constructor
  · intro hx
    rw [← (act g).symm_apply_apply x,← act_inv,act_def]
    exact BPos.map_fil _ hx
  · intro hx; rw [act_def]; exact BPos.map_fil _ hx

lemma θ_act (g : GQp p) (x) : θ p (act g x) = g • θ p x := by
  rw [act_def,θ_def,BPos.theta_map,θ_def]
  exact PA.fieldIso_map (galInt g) (MulSemiringAction.toRingHom _ _ g)
    (galInt_coe g) _

lemma liftAlg_apply (x : Qpbar p) : liftAlg p x = algebraMap (Qpbar p) (BDPlus p) x :=
  by rfl

lemma act_alg (g : GQp p) (x : Qpbar p) :
    act g (algebraMap (Qpbar p) _ x) = algebraMap (Qpbar p) _ (g x) := by
  have hh : (act g).toAlgHom.comp (liftAlg p) = (liftAlg p).comp g.toAlgHom := by
    apply (trait (FontaineBase.root p O)).whole.ext_sep
    intro a
    rw [← θ_zero]
    change θ p (act g (liftAlg p a) - liftAlg p (g a)) = _
    rw [liftAlg_apply,liftAlg_apply,map_sub,θ_act,(θ p).commutes,
      (θ p).commutes,algebraMap_gqp_apply,sub_self]
  exact DFunLike.congr_fun hh x

lemma act_smul (g : GQp p) (a : Qpbar p) (x : BDPlus p) :
    act g (a • x) = (g a) • act g x := by
  rw [Algebra.smul_def,map_mul,act_alg,Algebra.smul_def]

end BDPlus

/-! Replacing integer rings along dense extensions. -/

namespace PA

variable (p) {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]

lemma red_dense (f : K →+* L) (hf : Isometry f) (hd : DenseRange f) :
    Function.Bijective (Red.map p (mapInt f hf)) := by
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := Red.surj _ _ x
    obtain ⟨b,rfl⟩ := Red.surj _ _ y
    rw [Red.map_of,Red.map_of,Red.eql,dvd_iff_norm_le,← map_sub,
      ← map_natCast (mapInt f hf)] at e
    have hm := (mapInt_isometry f hf).norm_map_of_map_zero (map_zero _)
    rwa [Red.eql,dvd_iff_norm_le,← hm (a-b),← hm (p : integers K)]
  · intro y
    obtain ⟨b,rfl⟩ := Red.surj _ _ y
    have hp : 0 < ‖(p : L)‖ := norm_pos_iff.mpr (qp_unit p L).ne_zero
    obtain ⟨a,ha⟩ := hd.exists_dist_lt (b : L) hp
    rw [dist_comm,dist_eq_norm] at ha
    have hm : a ∈ integers K := by
      rw [mem_integers,← hf.norm_map_of_map_zero (map_zero _)]
      calc
        _ = ‖(f a-b)+(b:L)‖ := by rw [sub_add_cancel]
        _ ≤ _ := (IsUltrametricDist.norm_add_le_max ..).trans
          (max_le (ha.le.trans (norm_p_lt_one p L).le) (norm_coe_le_one b))
    refine ⟨Red.of p _ ⟨a,hm⟩, ?_⟩
    rw [Red.map_of,Red.eql,dvd_iff_norm_le]
    exact ha.le

lemma redQbar :
    Function.Bijective (Red.map p (algebraMap (integers (Qpbar p)) (integers ℂ_[p]))) := by
  rw [← mapInt_algebraMap]
  exact red_dense p _ _ UniformSpace.Completion.denseRange_coe

lemma qbar_bij :
    Function.Bijective (BPos.map p (algebraMap (integers (Qpbar p)) (integers ℂ_[p]))) :=
  BPos.map_bij _ (redQbar p)

end PA

/-! Size. -/

namespace PA

open Cardinal

lemma cardSeq {A : Type} (h : #A ≤ 𝔠) : #(ℕ → A) ≤ 𝔠 := by
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right h).trans (by simp)

open Filter Topology in
lemma cardDense {A B : Type} [MetricSpace B] {f : A → B}
    (h : DenseRange f) (ha : #A ≤ 𝔠) : #B ≤ 𝔠 := by
  have H (x : B) : ∃ u : ℕ → A, Tendsto (f ∘ u) atTop (𝓝 x) := by
    obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (h x)
    choose u hu using hz
    exact ⟨u, by rwa [show f ∘ u = z from funext hu]⟩
  choose g hg using H
  exact (mk_le_of_injective (show Function.Injective g from fun x y e =>
    tendsto_nhds_unique (hg x) (by rw [e]; exact hg y))).trans (cardSeq ha)

lemma cardQp (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ 𝔠 :=
  cardDense (Padic.denseRange_ratCast p)
    (mk_le_aleph0.trans aleph0_lt_continuum.le)

lemma cardQpbar (p : ℕ) [Fact p.Prime] : #(Qpbar p) ≤ 𝔠 :=
  (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (Qpbar p)).trans
    (max_le (cardQp p) aleph0_lt_continuum.le)

lemma cardCp (p : ℕ) [Fact p.Prime] : #ℂ_[p] ≤ 𝔠 :=
  cardDense UniformSpace.Completion.denseRange_coe (cardQpbar p)

end PA

open Cardinal in
lemma Trait.card {R k : Type} [CommRing R] [Field k] {r : R} {f : R →+* k}
    (t : Trait r f) (h : #k ≤ 𝔠) : #R ≤ 𝔠 := by
  choose g hg using t.surj
  choose d hd using fun x => show ∃ y, x-g (f x) = r*y from
    (t.ker _).mp (by rw [map_sub,hg,sub_self])
  let c (x : R) (n : ℕ) := f (d^[n] x)
  refine (mk_le_of_injective (f := c) ?_).trans (PA.cardSeq h)
  intro x y e
  apply t.whole.eq
  intro n
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have estep : c (d x) = c (d y) := funext (fun m => congrFun e (m+1))
    have ef : f x = f y := congrFun e 0
    rw [← sub_sub_sub_cancel_right x y (g (f x)),hd,ef,hd,← mul_sub,pow_succ']
    exact mul_dvd_mul_left _ (ih estep)

open Cardinal in
lemma BDPlus.card (p : ℕ) [Fact p.Prime] : #(BDPlus p) ≤ 𝔠 :=
  (trait (FontaineBase.root p _)).card (PA.cardCp p)

end

end OAI.NumberTheory.Transcendence.Deep
