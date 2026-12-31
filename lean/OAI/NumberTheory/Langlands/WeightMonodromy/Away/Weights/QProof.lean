module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Attainment
public import OAI.NumberTheory.Langlands.FRep.Exceptional
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.NumberInput
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Propagation
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.QPurity
public import OAI.NumberTheory.Langlands.TraceAPI
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Peel
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Rational
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.StableRoots
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.RootBound

/-!
# Purity over the rationals by peeling the polygon
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open Langlands

set_option autoImplicit false

open _root_.Filter

variable {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal ℚ)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

open Langlands.FRep

lemma minimize [Normal ℚ E] (h : X.TraceOK) (r : X.Recognized ι E β) :
    ∃ t ≤ β, Extremal X ι E t := by
  let s := {t | X.Recognized ι E t}
  have sp : ∀ t ∈ s, 0 ≤ t := fun _ ht => ht.nonneg
  have sn : s.Nonempty := ⟨_,r⟩
  have lo (t) (ht : t ∈ s) : sInf s ≤ t := csInf_le ⟨0,sp⟩ ht
  refine ⟨_, lo β r, h, ⟨r.finite, le_csInf sn sp, r.jordan, r.integral, ?_⟩, inferInstance,
    fun ht => lo _ ht⟩
  intro v hv x hx
  refine ⟨(r.bound v hv x hx).1, fun z hz => ?_⟩
  have qp : (0 : ℝ) < v.q := by exact_mod_cast v.q_pos
  refine (isClosed_le continuous_const (Real.continuous_const_rpow qp.ne')).closure_subset ?_
  exact closure_mono (fun t (ht : t ∈ s) => (ht.bound v hv x hx).2 z hz)
    (csInf_mem_closure sn ⟨0,sp⟩)

open IntermediateField in
lemma kronecker {k : Type} [Field k] [CharZero k] (x : k) (ne : x ≠ 0) (i : IsIntegral ℤ x)
    (b : AllNormLe x 1) : HasAllNorm x 1 := by
  let K := ℚ⟮x⟯
  let y : K := ⟨x, mem_adjoin_simple_self _ _⟩
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional b.1.isIntegral
  let : NumberField K := ⟨⟩
  have c : AllNormLe y 1 := (allNormLe_map_iff K.val).mp b
  have j : IsIntegral ℤ y := (integral_image K.val.toRingHom y).mp i
  have nz : y ≠ 0 := fun e => ne (congrArg Subtype.val e)
  obtain ⟨n,hn,eq⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ nz j
    (fun σ => (c.map σ).norm_le)
  change HasAllNorm (K.val y) 1
  refine HasAllNorm.of_pow hn zero_le_one ?_
  rw [← map_pow, eq, map_one, one_pow]
  exact hasAllNorm_one

open scoped ComplexConjugate

lemma extract [Normal ℚ E] (h : X.Recognized ι E β) (f : Fraction β) {v : FinPlace ℚ} (hv : X.BigGood v)
    (purity : ∀ x ∈ X.aFrobRoots v, HasAllNorm x ((v.q : ℝ)^β)) (hn : X.aFrobTrace v ≠ 0) :
    ∃ x ∈ E, x ^ f.d = v.q ^ (2 * f.n) := by
  obtain ⟨s,hs,eq⟩ := exists_stable (h.roots hv)
  let a := s.sum
  let b := (s.map (·⁻¹)).sum

  unfold aFrobRoots at eq
  have ha : ι a = X.aFrobTrace v := by unfold a; rw [map_multiset_sum, eq, X.sum_roots]; rfl
  have hb : ι b = X.dual.aFrobTrace v := by
    unfold b
    rw [map_multiset_sum, aFrobTrace, ← X.dual.sum_roots, roots_dual, ← eq]
    simp only [Multiset.map_map, Function.comp_def, map_inv₀]
  let σ := (exists_padic_complex_equiv p).some.toRingHom
  let τ := σ.comp ι
  obtain ⟨c,hc⟩ := conjugation τ
  have qp : (0 : ℝ) < v.q := by exact_mod_cast v.q_pos
  have star := conj_frob_trace σ (Real.rpow_pos_of_pos qp β) purity
  rw [← ha, ← hb] at star
  change conj (τ a) = _ * τ b at star
  have nz : τ b ≠ 0 := by
    intro e
    rw [e, mul_zero, map_eq_zero] at star
    exact hn (ha.symm.trans ((map_eq_zero σ).mp star))
  refine ⟨c a / b,E.div_mem ?_ hs.inv.sum, τ.injective ?_⟩
  · have : a ∈ E := hs.sum
    exact (show _ = c a from @AlgEquiv.restrictNormal_apply _ _ _ _ _ E ‹Normal ℚ E› c ⟨a,this⟩) ▸
      (c.restrictNormal E ⟨a,this⟩).property
  · rw [map_pow, map_div₀, hc, star, mul_div_cancel_right₀ _ nz, map_pow, map_natCast,
      pow_right_comm, ← Complex.ofReal_pow, f.clear qp.le, Complex.ofReal_pow,
      Complex.ofReal_natCast, pow_mul']

lemma integer [Normal ℚ E] [PNT.FrobeniusDensity]
    (num : NumberInput) (ok : X.TraceOK) (r : X.Recognized ι E β) (f : Fraction β)
    (pos : 0 < X.dim) (pure : ∀ᶠ v in cofinite,
      ∀ x ∈ X.aFrobRoots v, HasAllNorm x ((v.q : ℝ)^β)) :
    ∃ w : ℕ, (w : ℝ) = 2 * β := by
  let := r.finite
  have picks := ((ok.eventually_bigGood.and pure).and (num E).1).degreeOne
  obtain ⟨_,nz,v,⟨⟨hv,pure⟩,dvd⟩,g,rfl⟩ := dense_iff_inter_open.mp
    (PNT.FrobeniusDensity.dense_arithmetic picks)
    {g | X.char g ≠ 0} (isOpen_ne_fun ok.isContinuous.continuous_char continuous_const)
    ⟨1,by simpa using pos.ne'⟩
  rw [Set.mem_ofPred, X.char_conj] at nz
  obtain ⟨x,hx,eq⟩ := extract r f hv pure nz
  obtain ⟨w,hw⟩ := dvd x hx _ _ f.pos eq
  have ew : (w : ℝ) = 2 * β := by
    have ee : (2 : ℝ) * f.n = f.d * w := by exact_mod_cast hw
    have nd : (f.d : ℝ) ≠ 0 := by exact_mod_cast f.pos.ne'
    apply mul_left_cancel₀ nd
    rw [← ee, ← f.eq]
    ring
  exact ⟨w, ew⟩

public theorem proveQ [RecognitionTheorem] [WeightCyclo] [PNT.FrobeniusDensity]
    (num : NumberInput) (att : Attainment)
    (law : ∀ (p : ℕ) [Fact p.Prime], Propagation.TensorLaw (QpBar p) (AbsGal ℚ)) :
    QPurity := by
  intro p _ X ι E _ β ok r
  induction X using dim_induction generalizing β with
  | step X ih =>
    obtain ⟨t,le,h⟩ := minimize ok r
    rcases h.nonneg.eq_or_lt with eq|hb
    · subst t
      have pure v (hv : X.BigGood v) : X.WeightAt v 0 := by
        intro x hx
        have nz : x ≠ 0 := by rintro rfl; simp [aFrobRoots] at hx
        have b := h.bound v hv x hx
        rw [Real.rpow_zero] at b
        simpa using kronecker x nz (h.integral v hv x hx) b
      exact .of_pure ⟨0,rfl,by push_cast; linarith,fun _ => rfl⟩
        (goodWeight_iff.mpr (ok.eventually_bigGood.mono pure)) pure
    obtain ⟨bad,U,Y,face,ses,up,ur,yr⟩ := peel num att (law p) h hb
    refine .extension ses ?_ ?_
    · obtain ⟨f⟩ := rational att h hb
      obtain ⟨w,ew⟩ := integer num (ok.of_subquotient ses.isSubquotient_left)
        ur f up (ok.eventually_bigGood.mono face)
      have pure v (hv : X.BigGood v) : U.WeightAt v w := by
        rw [WeightAt, Int.cast_natCast, ew, mul_div_cancel_left₀ _ (two_ne_zero' _)]
        exact face _ hv
      exact .of_pure ⟨w,rfl,by linarith,fun hv => (bad hv).elim⟩
        (goodWeight_iff.mpr (ok.eventually_bigGood.mono pure)) pure
    · intro Z hs sub
      have yl := ses.isSubquotient_right
      have lt : Y.dim < X.dim := ses.dim.symm ▸ Nat.lt_add_of_pos_left up
      obtain ⟨_,⟨w,rfl,ws,_⟩,g,pure⟩ := ih Y lt (ok.of_subquotient yl) yr Z hs sub
      exact ⟨w,⟨w,rfl,by linarith,fun hv => (bad hv).elim⟩,g,
        fun v hv => pure v (BigGood.of_subquotient hv yl)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
