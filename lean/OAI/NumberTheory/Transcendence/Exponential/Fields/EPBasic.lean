module

public import OAI.NumberTheory.Transcendence.Exponential.Fields.EPSpec
public import OAI.NumberTheory.Transcendence.Exponential.CM.Theory
public import OAI.NumberTheory.Transcendence.Exponential.Monomial
public import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
public import OAI.NumberTheory.Transcendence.Groups.Affine.Regular
import OAI.NumberTheory.Transcendence.Exponential.CharBasic
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational

/-!
# CM periods and exponentials: the monomial grading theorem

Applications include the pair and rational function theorems, all-rank
support and lattice theorems and the non-real case. We deduce the grading
by first working in a finite system capturing (a finite list of) CM periods
as character periods up to powers. In this system the character periods
admit a free monomial grading by genericity. Any algebraic dependence of
the exponential then reduces to a character period by character obstruction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex IntermediateField Set Groups Matrix Arith
open scoped Real ComplexConjugate

/-! ## Character space -/

section

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {p : G}

def charValues (p : G) : Submonoid ℂ where
  carrier := {x | ∃ χ : G →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧ (χ p : ℂ) = x}
  one_mem' := ⟨1, regular_const, rationalOn_const isRationalPoint_one, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨χ,hχ,hχ',rfl⟩ ⟨ψ,hψ,hψ',rfl⟩
    exact ⟨χ * ψ, hχ.mul hψ, hχ'.mul hψ', rfl⟩

def charSpace (p : G) : Submodule ℚ MClass := Submodule.span ℚ (mclass '' (charValues p : Set ℂ))

theorem charSpace_mem {χ : G →* ℂˣ} (h : Regular χ) (hr : RationalOn qbar χ) :
    mclass (χ p) ∈ charSpace p :=
  Submodule.subset_span (mem_image_of_mem mclass ⟨χ,h,hr,rfl⟩)

theorem charSpace_mem_of_power {χ : G →* ℂˣ} (h : Regular χ) (hr : RationalOn qbar χ)
    {a : ℕ} (ha : 0 < a) {m : MClass} (he : mclass (χ p) = a • m) :
    m ∈ charSpace p := by
  apply (Submodule.smul_mem_iff _ (show (a : ℚ) ≠ 0 by positivity)).mp
  rw [Nat.cast_smul_eq_nsmul, ← he]
  exact charSpace_mem h hr

theorem charSpace_le (p : G) : mField qbar (charSpace p) ≤ (matrixField qbar p.val).acl := by
  rw [charSpace, mField_span]
  apply acl_mono
  apply adjoin_le_iff.mpr
  rintro _ ⟨χ,-,hr,rfl⟩
  exact hr.unit_mem_matrixField p

/-- Dedekind independence of distinct characters evaluated at a generic point. -/
theorem li_eval {K : Type} [Field K] [Algebra K ℂ] (h : zClosureOver K {p.val} = (G : Set _))
    {ι : Type*} (χ : ι → G →* ℂˣ) (hr : ∀ i, Regular (χ i)) (hq : ∀ i, RationalOn K (χ i))
    (hi : Function.Injective χ) :
    LinearIndependent K fun i => (χ i p : ℂ) := by
  have hg : DefinedOver K (G : Set (GL n ℂ)) := h ▸ definedOver_zClosureOver
  let ev := (rpoint K p).toLinearMap
  have he : ev.ker = ⊥ := by
    apply le_bot_iff.mp
    intro f hf
    refine (Submodule.mem_bot K).mpr (Subtype.ext (funext fun y => ?_))
    have hy : y.val ∈ zClosureOver K (Subtype.val '' ({p} : Set G)) := by
      rw [image_singleton, h]
      exact y.prop
    exact (hg.mem_zClosureOver_iff_rcoords.mp hy) f (by rintro _ rfl; exact hf)
  let a (i : ι) := (hr i).units_val.rcoord (K := K) (rationalOn_iff.mpr (by
    intro σ hσ x y e
    exact congrArg Units.val ((hq i).twist_eq hσ e)))
  suffices LinearIndependent K a from this.map' ev he
  apply LinearIndependent.of_comp (rcoords K _).val.toLinearMap
  refine LinearIndependent.restrict_scalars (smul_left_injective K (one_ne_zero (α := ℂ))) ?_
  apply (linearIndependent_monoidHom G ℂ).comp (fun i => (Units.coeHom ℂ).comp (χ i))
  exact fun i j hij => hi (MonoidHom.ext fun x => Units.ext (DFunLike.congr_fun hij x))

theorem free_charSpace (h : zClosureOver qbar {p.val} = (G : Set _)) :
    MonomialFree qbar (charSpace p) := by
  apply MonomialFree.of_li_in (charValues p) le_rfl
  intro J x hm hi _
  choose χ hr hq he using hm
  have e : (fun i => (χ i p : ℂ)) = x := funext he
  rw [← e]
  exact li_eval h χ hr hq fun i j hij => hi (by simp only [Function.comp_apply, ← he, hij])

theorem CharObstruction.exp_charSpace (h : CharObstruction G p) (σ : Scale) {β : ℂ}
    (hβ : β ∈ qbar) (hx : exp β ∈ (matrixField qbar p.val).acl) :
    mclass (exp β) ∈ charSpace p := by
  obtain ⟨a, ha, χ, hr, hq, he⟩ := h.obstruction_exact σ ⟨β,hβ⟩ (mem_acl.mp hx)
  apply charSpace_mem_of_power hr hq ha
  rw [← mclass_pow]
  exact ((mclass_eq_iff (pow_ne_zero _ (exp_ne_zero _)) (Units.ne_zero _)).mpr he).symm

theorem CharObstruction.free_twist (h : CharObstruction G p) (σ : Scale) {β : ℂ}
    (hβ : β ∈ qbar) :
    MonomialFree qbar (charSpace p ⊔ Submodule.span ℚ {mclass (exp β)}) :=
  (free_charSpace (h.generic σ)).sup_span_singleton fun hx =>
    h.exp_charSpace σ hβ (charSpace_le p hx)

end

theorem has_scale (h : ScaleExistence) : Nonempty Scale :=
  ⟨(h Nat.succ Nat.succ_pos
    (Filter.tendsto_atTop_mono (fun n => n.le_succ) Filter.tendsto_id) _ (Ultrafilter.of_le _)).choose⟩

/-! ## Grading via finite capture -/

namespace EP

def D (β : ℂ) : Submodule ℚ MClass :=
  cmSpace ⊔ Submodule.span ℚ {mclass (exp β)}

class Grading : Prop where
  free {β : ℂ} : β ∈ qbar → MonomialFree qbar (D β)

theorem Grading.assemblyStep [CMTheory] (h : ScaleExistence) : Grading := by
  obtain ⟨σ⟩ := has_scale h
  constructor
  intro β hβ ι a hm hi
  choose x hx y hy e using fun i => Submodule.mem_sup.mp (hm i)
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  obtain ⟨n, _, _, G, p, -, -, -, h, hc⟩ :=
    CMTheory.capture (hs.image x).toFinset (by
      intro m hm
      obtain ⟨i, -, rfl⟩ := (hs.image x).mem_toFinset.mp hm
      exact hx i)
  apply h.free_twist σ hβ _ (hi.comp _ Subtype.val_injective)
  rintro ⟨i, hi⟩
  obtain ⟨a, ha, χ, hr, hq, he⟩ := hc _ ((hs.image x).mem_toFinset.mpr ⟨_, hi, rfl⟩)
  exact Submodule.mem_sup.mpr ⟨_, charSpace_mem_of_power hr hq ha he, _, hy i, e i⟩

variable {β x y u t : ℂ}

theorem cm_le_D (β : ℂ) : cmSpace ≤ D β := le_sup_left
theorem exp_D (β : ℂ) : mclass (exp β) ∈ D β :=
  Submodule.mem_sup_right (Submodule.subset_span rfl)

theorem mem_twisted : x ∈ twisted β ↔ x ≠ 0 ∧ mclass x ∈ D β := by
  constructor
  · rintro ⟨r, u, hu, rfl⟩
    have he : mclass (exp (r * β)) = r • mclass (exp β) := by
      rw [← Rat.smul_def, mclass_exp, mclass_exp, map_smul]
    refine ⟨mul_ne_zero (exp_ne_zero _) hu.1, ?_⟩
    rw [mclass_mul (exp_ne_zero _) hu.1, he]
    exact add_mem ((D β).smul_mem _ (exp_D β)) (cm_le_D β hu.2)
  · rintro ⟨hx, hm⟩
    obtain ⟨c, hc, d, hd, e⟩ := Submodule.mem_sup.mp hm
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hd
    refine ⟨r, _, ⟨div_ne_zero hx (exp_ne_zero _), ?_⟩, (mul_div_cancel₀ x (exp_ne_zero _)).symm⟩
    rw [mclass_div hx (exp_ne_zero _), ← Rat.smul_def, ← e,
      mclass_exp, mclass_exp, map_smul, add_sub_cancel_right]
    exact hc

theorem twist_mem (β : ℂ) (hu : u ∈ C) : exp β * u ∈ twisted β :=
  ⟨1, u, hu, by simp⟩

theorem conj_class [CMTheory] (hx : mclass x ∈ cmSpace) : mclass (conj x) = mclass x := by
  rw [mclass_conj, CMTheory.conj_eq hx]

section

variable [Grading]

theorem free_cm : MonomialFree qbar cmSpace :=
  (Grading.free (one_mem qbar)).mono (cm_le_D _)

omit [Grading] in
theorem ai_pair {X : Submodule ℚ MClass} (h : MonomialFree qbar X)
    (hx : mclass x ∈ X) (hy : mclass y ∈ X) :
    AlgebraicIndependent qbar ![x,y] ↔ LinearIndependent ℚ ![mclass x,mclass y] := by
  rw [h.ai_iff, show mclass ∘ ![x,y] = ![mclass x,mclass y] by ext i; fin_cases i <;> rfl]
  intro i
  fin_cases i
  · exact hx
  · exact hy

theorem PairTheorem.assemblyStep : PairTheorem :=
  fun β h _ _ hu _ ht => (ai_pair (Grading.free h)
    (mem_twisted.mp (twist_mem β hu)).2 (cm_le_D β ht.2)).mpr

theorem LatticeCriterion.assemblyStep : LatticeCriterion := by
  intro β h _ hu I t ht
  rw [range_comp]
  apply (Grading.free h).mem_adjoin_iff _ (mem_twisted.mp (twist_mem β hu)).2
  rintro _ ⟨i,rfl⟩
  exact cm_le_D β (ht i).2

omit [Grading] in
theorem RationalTheorem.assemblyStep (hL : LatticeCriterion) : RationalTheorem := by
  intro β h _ u hu t ht hi R hR
  have hm := (hL β h u hu _ t ht).mp (hR ▸ (hi.aevalEquivField R).prop)
  have hne := mul_ne_zero (exp_ne_zero β) hu.1
  obtain ⟨v,c,e⟩ := (mclass_mem_span_int hne (fun i => (ht i).1)).mp hm
  have hc : c ≠ 0 := by rintro rfl; exact hne (by simpa using e)
  rw [Finsupp.prod_fintype _ _ (fun i => zpow_zero _), Fin.prod_univ_two] at e
  let f := (adjoin qbar (range t)).val.comp hi.aevalEquivField.toAlgHom
  have hf (i : Fin 2) : f (Z i) = t i := (hi.aevalEquivField_algebraMap_apply_coe _).trans
    (MvPolynomial.aeval_X _ _)
  refine ⟨c, v 0, v 1, hc, (show Function.Injective f from f.injective) ?_⟩
  rw [show f R = _ from hR, e, mul_assoc, map_mul, map_mul, map_zpow₀, map_zpow₀,
    hf, hf, AlgHom.commutes]
  rfl

omit [Grading] in
theorem cancel {s : Set ℂ} {V : Type} {X : Submodule ℚ MClass}
    (f : MClass → V) (h : MonomialFree qbar X) (hm : ∀ x ∈ s, mclass x ∈ X) :
    Cancellation s (f ∘ mclass) := by
  classical
  exact fun _ _ _ hx _ e v => h.support (fun i _ => hm _ (hx i)) e (fun m => f m = v)

theorem Support.assemblyStep : Support where
  trdeg_eq _ h _ _ hx := (Grading.free h).trdeg_eq_range fun i => (mem_twisted.mp (hx i)).2
  cancellation _ h := cancel id (Grading.free h) fun _ hx => (mem_twisted.mp hx).2
  li _ h _ _ hx := (Grading.free h).li_qbar_iff (fun i => (mem_twisted.mp (hx i)).2)
    (fun i => (mem_twisted.mp (hx i)).1)
  mul β x hx y hy := by
    rw [mem_twisted] at *
    exact ⟨mul_ne_zero hx.1 hy.1, (mMonoid (D β)).mul_mem hx.2 hy.2⟩
  one _ := mem_twisted.mpr ⟨one_ne_zero, by simp⟩
  inv β x hx := by
    rw [mem_twisted] at *
    exact ⟨inv_ne_zero hx.1, by rw [mclass_inv]; exact neg_mem hx.2⟩

theorem Labels.assemblyStep [CMTheory] : Labels where
  exists_label := CMTheory.exists_label.imp fun _ h => h.1
  injective h := h.injOn
  conjugation _ hx := conj_class hx.2
  cancellation _ := cancel _ free_cm fun _ hx => hx.2
  trdeg_eq {L} h I x hx := by
    have hs : Submodule.span ℚ (range (mclass ∘ x)) ≤ cmSpace :=
      Submodule.span_le.mpr (range_subset_iff.mpr fun i => (hx i).2)
    rw [free_cm.trdeg_eq_range (fun i => (hx i).2), range_comp L, ← Submodule.map_span]
    refine (LinearEquiv.ofBijective (L.submoduleMap _) ⟨?_, L.submoduleMap_surjective _⟩).rank_eq
    intro a b e
    exact Subtype.ext (h.injOn (hs a.prop) (hs b.prop) (congrArg Subtype.val e))

omit [Grading] in
theorem lattice_le {I : Type} {t : I → ℂ} (ht : ∀ i, t i ∈ C) :
    Submodule.span ℤ (range (mclass ∘ t)) ≤ cmSpace.restrictScalars ℤ :=
  Submodule.span_le.mpr (range_subset_iff.mpr fun i => (ht i).2)

theorem li_laurent (h : β ∈ qbar) (hx : x ∈ twisted β)
    {I : Type} {t : I → ℂ} (ht : ∀ i, t i ∈ C) (hi : AlgebraicIndependent qbar t) :
    LinearIndependent qbar (Sum.elim (laurent t) (fun v => x * laurent t v)) ↔
      mclass x ∉ Submodule.span ℤ (range (mclass ∘ t)) := by
  let L := Finsupp.linearCombination ℤ (mclass ∘ t)
  have hL : Function.Injective L := linearIndependent_rat_iff_int.mp (li_mclass_of_ai hi)
  have hn (v) : laurent t v ≠ 0 :=
    Finsupp.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (ht i).1
  have he (v) : mclass (laurent t v) = L v := mclass_eval_int (fun i => (ht i).1) v
  obtain ⟨hx,hxm⟩ := mem_twisted.mp hx
  have e : mclass ∘ Sum.elim (laurent t) (fun v => x * laurent t v) =
      Sum.elim L (fun v => mclass x + L v) := by
    funext z
    cases z with
    | inl v => exact he v
    | inr v =>
      change mclass (x * _) = mclass x + _
      rw [mclass_mul hx (hn _), he]
  have hm (v) : L v ∈ D β := by
    apply cm_le_D β
    apply lattice_le ht
    rw [← Finsupp.range_linearCombination]
    exact ⟨v,rfl⟩
  rw [(Grading.free h).li_qbar_iff, e, Sum.elim_injective, ← Finsupp.range_linearCombination]
  · constructor
    · rintro h' ⟨a,ha⟩
      exact h'.2.2 a 0 (by rw [map_zero, add_zero]; exact ha)
    · intro h'
      refine ⟨hL, fun _ _ e => hL (add_left_cancel e), fun a b e => h' ⟨a - b, ?_⟩⟩
      change L _ = _
      rw [map_sub, e, add_sub_cancel_right]
  · intro i
    rw [← Function.comp_apply (f := mclass), e]
    cases i with
    | inl v => exact hm v
    | inr v => exact add_mem hxm (hm v)
  · rintro (v | v)
    · exact hn v
    · exact mul_ne_zero hx (hn v)

end

/-! ## Nonreal exponents -/

def expSpace (B : Submodule ℚ ℂ) : Submodule ℚ MClass := B.map MClass.exp

/-- Exact Hermite-Lindemann plus Lindemann-Weierstrass, in grading form. -/
class ExpGrading : Prop where
  inj : InjOn MClass.exp qbar
  free : MonomialFree qbar (expSpace qbar.toSubalgebra.toSubmodule)

theorem qbar_conj (hx : x ∈ qbar) : conj x ∈ qbar :=
  (map_mem_algebraicClosure_iff (Complex.conjAe.restrictScalars ℚ).toAlgHom).mpr hx

section

variable [ExpGrading]

theorem exp_class_ne (h : β ∈ qbar) (hne : β ≠ 0) : mclass (exp β) ≠ 0 := by
  rw [mclass_exp, ← map_zero MClass.exp]
  exact fun e => hne (ExpGrading.inj h qbar.zero_mem e)

theorem real_of_exp_in [CMTheory] (h : β ∈ qbar) (hm : mclass (exp β) ∈ cmSpace) :
    β.im = 0 := by
  rw [← conj_eq_iff_im]
  apply ExpGrading.inj (qbar_conj h) h
  rw [← mclass_exp, ← mclass_exp, exp_conj, conj_class hm]

variable [Grading]

theorem ExceptionalLine.assemblyStep [CMTheory] : ExceptionalLine := by
  intro β h hne
  have he := exp_class_ne h hne
  refine ⟨he, fun t ht hnt => ?_⟩
  rw [ai_pair (Grading.free h) (exp_D β) (cm_le_D β ht.2),
    LinearIndependent.pair_iff' he, not_forall, Submodule.mem_span_singleton]
  simp only [not_not, ne_eq]
  refine ⟨trivial, ?_⟩
  rintro ⟨a,ha⟩
  apply real_of_exp_in h
  have hn : a ≠ 0 := by rintro rfl; exact hnt (ha.symm.trans (zero_smul _ _))
  exact (cmSpace.smul_mem_iff hn).mp (ha.symm ▸ ht.2)

theorem Cosets.assemblyStep [CMTheory] : Cosets where
  cancellation β h x hx z hz I t ht := by
    intro L
    apply cancel id (Grading.free h)
    rintro y ⟨-,hy⟩
    have haux (w) (hw : w ∈ twisted β) (hm : mclass y - mclass w ∈ L) :
        mclass y ∈ D β :=
      sub_add_cancel (mclass y) (mclass w) ▸ add_mem (cm_le_D β (lattice_le ht hm)) (mem_twisted.mp hw).2
    exact hy.elim (haux x hx) (haux z hz)
  laurent_pair β h u hu _ _ ht hi := li_laurent h (twist_mem β hu) ht hi
  automatic β h him u hu _ _ ht hx := by
    apply him
    apply real_of_exp_in h
    have hm : mclass (exp β * u) ∈ cmSpace := lattice_le ht hx
    rw [mclass_mul (exp_ne_zero _) hu.1] at hm
    exact add_sub_cancel_right (mclass (exp β)) (mclass u) ▸ sub_mem hm hu.2

end

theorem I_alg : I ∈ qbar := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [I_sq]
  exact isAlgebraic_one.neg

theorem exp_alg_trig (K : IntermediateField qbar ℂ) (b : ℂ) {s : ℂ}
    (hs : s ∈ ({sin b, cos b, tan b} : Set ℂ)) (hm : s ∈ K) :
    IsAlgebraic K (exp (b * I)) := by
  have hc2 : cos b ^ 2 ∈ K := by
    rcases hs with rfl | rfl | (rfl : s = _)
    · rw [cos_sq']; exact sub_mem (one_mem _) (pow_mem hm _)
    · exact pow_mem hm _
    · by_cases h : cos b = 0
      · simp [h]
      have : 1 + tan b ^ 2 = (cos b ^ 2)⁻¹ := by
        rw [tan_eq_sin_div_cos]; field_simp; rw [add_comm, sin_sq_add_cos_sq]
      rw [← inv_inv (cos b ^ 2), ← this]
      exact K.inv_mem (add_mem (one_mem _) (pow_mem hm _))
  have hs2 : sin b ^ 2 ∈ K := by rw [sin_sq]; exact sub_mem (one_mem _) hc2
  have sel (x) (h : x ^ 2 ∈ K) : IsAlgebraic K x :=
    IsAlgebraic.of_pow (n := 2) (by decide) (mem_acl.mp (le_acl _ h))
  rw [exp_mul_I]
  exact (sel _ hc2).add ((sel _ hs2).mul (mem_acl.mp (K.acl.algebraMap_mem ⟨I, I_alg⟩)))

theorem Trig.assemblyStep (hE : ExceptionalLine) : Trig := by
  intro b hb hne t ht hnt s hs
  let β : ℂ := b * I
  have him : β.im ≠ 0 := by simpa [β] using hne
  have hn : β ≠ 0 := fun e => him (by rw [e]; rfl)
  have h : AlgebraicIndependent qbar ![exp β, t] := by
    by_contra hh
    exact him (((hE β (mul_mem hb I_alg) hn).2 t ht hnt).2 hh)
  apply h.replace_singletons
  intro i
  fin_cases i
  · exact exp_alg_trig _ _ hs (mem_adjoin_simple_self _ _)
  · exact mem_acl.mp (le_acl _ (mem_adjoin_simple_self _ _))

end EP

end OAI.NumberTheory.Transcendence.Exponential
