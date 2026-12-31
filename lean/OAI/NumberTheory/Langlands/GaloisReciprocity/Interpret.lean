module

import OAI.NumberTheory.Langlands.FRep.FRepSimple

import OAI.NumberTheory.Langlands.FinPlace.Residue

public import OAI.NumberTheory.Langlands.GaloisReciprocity.AlgebraicArch
public import OAI.NumberTheory.Langlands.ArchUnique
public import OAI.NumberTheory.Langlands.GaloisReciprocity.IsobarProof
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ReciprocityProof

import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.LocalWeil.ArchTime
import OAI.NumberTheory.Langlands.FRep.GeomBasic
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.GeoAPI

/-!
# Relating normalizations

The almost-everywhere polynomial criterion for a pair in the
unitary normalization is exactly the isobar criterion. We also
record explicitly how the angle/signs conclusions determine the
archimedean parameters and give the stated character formula.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Langlands

open Langlands.GlobalLanglandsGroup _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

open Langlands.WeilDegree Langlands.HasTime _root_.NumberField

variable {n : ℕ} {w : ℤ}

lemma roots_finite_twist (v : FinPlace F)
    (Q : Param (LocalWeil v.Comp × SU2)) (s : ℂ) :
    (Q.twist s).roots ((frob _)⁻¹, 1) =
      (Q.roots ((frob _)⁻¹, 1)).map ((v.q : ℂ)^(-s) * ·) := by
  have ht : time (((frob _)⁻¹, 1) : LocalWeil v.Comp × SU2) = -Real.log v.q := by
    change time ((frob (LocalWeil v.Comp))⁻¹) = _
    rw [time_inv, WeilDegree.time_eq, LocalWeil.q_eq, FinPlace.resCard_comp]
    simp
  have hq : 0 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q.le.trans_lt' zero_lt_one
  rw [Param.roots_twist, ht, Complex.ofReal_neg, Complex.ofReal_log hq.le,
    Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'),
    mul_neg, mul_neg, mul_comm s]

lemma reciprocal_raw_iff [IsobarSatake] [NeZero n] (π : UCusp F n) (w : ℤ) :
    Reciprocal ι X (raw (π, w)) ↔ IsobarMatch ι X w (Isobar.of π) := by
  apply eventually_congr
  filter_upwards [IsobarSatake.unramified (Isobar.of π)] with v hv
  let R := (raw (π, w)).params.finite v
  have he : π.params.finite v = R.twist (w/2) := by
    simp [R, RealCusp.params, raw, neg_div]
  rw [euler_map_eq_roots_iff, IsobarSatake.satake _ _ hv, Isobar.params_of, he,
    roots_finite_twist, normalizedRoots, neg_div]
  have hi : Function.Injective ((v.q : ℂ)^(-(w/2 : ℂ)) * ·) :=
    mul_right_injective₀ (by rw [Complex.cpow_def_of_ne_zero (by
      exact_mod_cast (lt_trans zero_lt_one v.one_lt_q).ne')]; exact Complex.exp_ne_zero _)
  rw [← (Multiset.map_injective hi).eq_iff, Multiset.map_map]
  rfl

variable [PeriodRings]
variable (ι X)

/-- Raw archimedean comparison. -/
structure InfiniteMatch (w : ℤ) (f : InfFamily F) : Prop where
  angles (τ) : archWeightsOf f (ι.toRingHom.comp τ) =
    (X.ht τ).map fun a => (w+2*a, -(w : ℂ)/2)
  signs (v : InfinitePlace F) : v.IsReal →
    ι (X.char (v.loc.galMap (AbsGal.archConj v.Comp))) =
      Complex.I ^ w * (f v).char (LocalWeil.j v.Comp)

variable {ι X} {f g : InfFamily F}

lemma InfiniteMatch.unique (h : InfiniteMatch ι X w f) (h' : InfiniteMatch ι X w g) :
    f = g := by
  have hs (σ : F →+* ℂ) : ∃ τ, ι.toRingHom.comp τ = σ :=
    ⟨ι.symm.toRingHom.comp σ, RingHom.ext (fun x => ι.apply_symm_apply _)⟩
  apply infFamily_ext _ _ (-(w : ℂ)/2)
  · intro σ
    obtain ⟨τ, rfl⟩ := hs σ
    rw [h.angles];simp
  · funext σ
    obtain ⟨τ, rfl⟩ := hs σ
    rw [h.angles, h'.angles]
  · funext v
    unfold jTraceOf
    split
    · exact mul_left_cancel₀ (zpow_ne_zero w Complex.I_ne_zero)
        ((h.signs v ‹_›).symm.trans (h'.signs v ‹_›))
    · rfl

open scoped ComplexConjugate

lemma InfiniteMatch.complex_char (h : InfiniteMatch ι X w f)
    (τ : F →+* QpBar p) (z : ℂˣ) :
    (f (InfinitePlace.mk (ι.toRingHom.comp τ))).char
        (Param.complexIn (archExtension (ι.toRingHom.comp τ)) z) =
      ((X.ht τ).map fun a => z.val ^ a * conj z.val ^ (-w-a)).sum := by
  let t := (X.ht τ).map fun a => (a, -w-a)
  have he : archWeightsOf f (ι.toRingHom.comp τ) = t.map algWeight := by
    dsimp only [t]
    rw [h.angles, Multiset.map_map]
    refine Multiset.map_congr rfl (fun a _ => ?_)
    dsimp [algWeight]
    push_cast; congr 1 <;> ring
  rw [(algebraic_weights_iff _ _ t).mp he z, Multiset.map_map]
  rfl

lemma AllPlaces.infinite [LocalWDData] {σ : RealCusp F n}
    (h : AllPlaces ι X σ w) : InfiniteMatch ι X w σ.params.infinite :=
  ⟨h.angles, h.signs⟩

lemma IsobarSpec.infinite [LocalWDData] {I : Isobar F}
    (h : IsobarSpec ι X w I) :
    InfiniteMatch ι X w (fun v => (I.params.infinite v).twist (-(w : ℂ)/2)) := by
  constructor
  · intro τ
    have ht := h.angles τ
    rw [archWeightsOf] at ht ⊢
    rw [Param.weights_twist, ht, Multiset.map_map]
    simp
  · intro v hv
    simpa [jTraceOf, hv, Param.char_twist] using h.signs v hv

variable (ι) [GeoAPI] [GeoWeightPurity]

/-- The homogeneous hypothesis with rational weight recovers
the integer-weight notation. (Representation assumed nonzero;
dimension zero satisfies all HasWeight hypotheses anyway.) -/
lemma homogeneous_weight {q : ℚ} (hx : X.Geometric) (hd : 0 < X.dim)
    (h : ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X →
      -Y.arithWeight = q) :
    ∃ w : ℤ, q = ↑w ∧ -X.arithWeight = ↑w ∧ X.HasWeight ι w := by
  obtain ⟨S, hs⟩ := X.exists_simple_sub hd
  have he : (X.sub S).IsSubquotient X := (X.ses_sub_quot S).isSubquotient_left
  have hg := hx.of_subquotient he
  obtain ⟨w, hw⟩ := hg.simple_weight hs ι
  have eq : q = ↑w := (h _ hs he).symm.trans
    (neg_eq_iff_eq_neg.mpr (hg.arithWeight_eq hw hs.dim_pos))
  have hw' : X.HasWeight ι w := (hx.hasWeight_iff ι w).mpr
    (fun Y hs hy => neg_eq_iff_eq_neg.mp ((h Y hs hy).trans eq))
  exact ⟨w, eq, neg_eq_iff_eq_neg.mpr (hx.arithWeight_eq hw' hd), hw'⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
