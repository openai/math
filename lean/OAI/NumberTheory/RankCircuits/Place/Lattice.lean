module

public import OAI.NumberTheory.RankCircuits.Place.Trace
public import OAI.NumberTheory.RankCircuits.Place.API

/-! # Divisor lattice -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter Real

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace AdFrame

def lat (a : Divisor K) : Submodule ℤ K where
  carrier := {x | ∀ v : FinPlace K, v.av x ≤ exp (a (.fin v))}
  zero_mem' := fun v => by rw [map_zero]; positivity
  add_mem' hx hy v := (v.ultra ..).trans (max_le (hx v) (hy v))
  smul_mem' z x hx v := by
    rw [zsmul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (v.av.nonneg _) (v.int_le _)).trans (hx v)

set_option backward.isDefEq.respectTransparency false in
lemma mem_zero {x : K} : x ∈ lat 0 ↔ IsIntegral ℤ x := by
  constructor
  · intro hx
    exact integral_of_fin fun p v => by simpa [FinPlace.av] using hx ⟨p,v⟩
  · intro hx v
    have h : ‖v.2 x‖ ≤ 1 := finEmb_norm_le_one v.2 ⟨x, hx⟩
    simpa [FinPlace.av] using h

omit [NumberField K] in
lemma mul_mem_lat {a b : Divisor K} {x y : K} (hx : x ∈ lat a) (hy : y ∈ lat b) :
    x * y ∈ lat (a + b) := by
  intro v
  rw [map_mul, Divisor.add_apply, exp_add]
  exact mul_le_mul (hx v) (hy v) (v.av.nonneg _) (exp_pos _).le

def zeroEquiv : lat (0 : Divisor K) ≃ₗ[ℤ] 𝓞 K where
  toFun x := ⟨_,mem_zero.mp x.prop⟩
  invFun x := ⟨_,mem_zero.mpr x.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [NumberField K] in
lemma av_eq_of_lt {v : FinPlace K} {x y : K} (h : v.av (x - y) < v.av y) :
    v.av x = v.av y := by
  apply le_antisymm
  · exact (sub_add_cancel x y) ▸ (v.ultra ..).trans (max_le h.le le_rfl)
  · have t := v.ultra (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, AbsoluteValue.map_neg] at t
    exact (le_max_iff.mp t).resolve_left h.not_ge

lemma realizes (a : Divisor K) (p : Nat.Primes) :
    ∃ x ∈ lat a, x ≠ 0 ∧ ∀ v : FinEmb K p, ‖v x‖ = exp (a (.fin ⟨p,v⟩)) := by
  classical
  obtain ⟨s,hs⟩ := out_finset ((cofinite_finPlace _).mp ((cofinite_place _).mp a.cofinite))
  let r (v : FinPlace K) := exp (a (.fin v))
  let b (v : FinPlace K) := Classical.epsilon fun x => v.av x = r v
  obtain ⟨x,hx,hx'⟩ := weak_finite (insert p s) b (by
    intro v w _ _ h; unfold b r; rw [h,a.consistent h]) r (fun _ => exp_pos _)
  have he (v : FinPlace K) (hv : v.1 ∈ insert p s) : v.av x = r v := by
    have hb : v.av (b v) = r v := Classical.epsilon_spec (a.realized v)
    exact (av_eq_of_lt ((hx v hv).trans_eq hb.symm)).trans hb
  refine ⟨x,fun v => ?_,?_,fun v => he ⟨p,v⟩ (by simp)⟩
  · by_cases hv : v.1 ∈ insert p s
    · exact (he v hv).le
    · have : a (.fin v) = 0 := hs _ (fun h => hv (Finset.mem_insert_of_mem h)) _
      rw [this, exp_zero]
      exact hx' v hv
  · rintro rfl
    obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
    exact (exp_pos _).ne ((map_zero _).symm.trans (he ⟨p,v⟩ (by simp)))

lemma inject (a b : Divisor K) :
    ∃ f : lat a →ₗ[ℤ] lat b, Function.Injective f := by
  obtain ⟨x,hx,hne,_⟩ := realizes (b - a) ⟨2,Nat.prime_two⟩
  let f : lat a →ₗ[ℤ] K := (LinearMap.mulLeft ℤ x).comp (lat a).subtype
  refine ⟨f.codRestrict _ (fun y => ?_), fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ hne (congrArg Subtype.val h))⟩
  change x * ↑y ∈ lat b
  simpa using mul_mem_lat hx y.prop

abbrev Chart (a : Divisor K) := Basis (Arch K) ℤ (lat a)

lemma card_arch : Fintype.card (Arch K) = finrank ℚ K := Embeddings.card ..

lemma chart_exists (a : Divisor K) : Nonempty (Chart a) := by
  obtain ⟨f,hf⟩ := inject a 0
  obtain ⟨g,hg⟩ := inject 0 a
  have : Module.Finite ℤ (lat (0 : Divisor K)) :=
    Module.Finite.of_injective zeroEquiv.toLinearMap zeroEquiv.injective
  have := Module.Finite.of_injective _ hf
  have e := le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
    (LinearMap.finrank_le_finrank_of_injective hg)
  rw [zeroEquiv.finrank_eq, RingOfIntegers.rank] at e
  let b := Free.chooseBasis ℤ (lat a)
  exact ⟨b.reindex (Fintype.equivOfCardEq (by rw [card_arch, ← finrank_eq_card_basis b,e]))⟩

def Polar (a : Divisor K) (y : K) : Prop :=
  ∀ x : lat a, ∃ z : ℤ, Algebra.traceForm ℚ K x y = z

lemma polar_vector {a : Divisor K} (b : Chart a) (v : Arch K → ℤ) :
    ∃ y, Polar a y ∧ ∀ i, Algebra.traceForm ℚ K (b i) y = v i := by
  classical
  have h : LinearIndependent ℚ (fun i => (b i : K)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' (lat a).subtype (by simp))
  let c := basisOfLinearIndependentOfCardEqFinrank h card_arch
  have hc (i) : c i = b i := by simp [c, basisOfLinearIndependentOfCardEqFinrank]
  let y := ∑ j, (v j : ℚ) • c.traceDual j
  have e (i) : Algebra.traceForm ℚ K (b i) y = v i := by
    rw [← hc]
    simp only [y, map_sum, map_smul, Algebra.traceForm_apply, Basis.trace_mul_traceDual]
    simp
  refine ⟨y,fun x => ⟨∑ i, b.repr x i * v i, ?_⟩,e⟩
  let f := (((Algebra.traceForm ℚ K).flip y).restrictScalars ℤ).comp (lat a).subtype
  change f x = _
  conv => lhs; rw [← b.sum_repr x, map_sum]
  have ef (i) : f (b i) = v i := e i
  simp only [map_smul, ef, zsmul_eq_mul, Int.cast_sum, Int.cast_mul]

/-- Polar lattice elements obey degree bounds, not necessarily individual place bounds,
because of the different. -/
def Healthy (a : Divisor K) (x : K) : Prop :=
  ∀ p : Nat.Primes, - (finrank ℚ K : ℝ) * diffLog K p ≤
    ∑ v : FinEmb K p, (a - Divisor.prin x) (.fin ⟨p,v⟩)

lemma healthy_of_mem {a : Divisor K} {x : K} (hx : x ≠ 0) (h : x ∈ lat a) : Healthy a x := by
  intro p
  calc
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (deg_cast_pos K).le) (diffLog_nonneg ..)
    _ ≤ _ := Finset.sum_nonneg fun v _ => sub_nonneg.mpr
      ((log_le_iff_le_exp ((Place.fin _).abs.pos hx)).mpr (h ⟨p,v⟩))

lemma healthy_of_polar {a : Divisor K} {y : K} (hy : y ≠ 0) (h : Polar a y) :
    Healthy (-a) y := by
  intro p
  obtain ⟨x,hx,hne,he⟩ := realizes a p
  have hd : PadTrace.IsDual p (x * y) := by
    intro t
    have hm : t * x ∈ lat a := by simpa using mul_mem_lat (x := (t:K)) (mem_zero.mpr t.prop) hx
    obtain ⟨z,hz⟩ := h ⟨_,hm⟩
    change Algebra.trace ℚ K (t * x * y) = z at hz
    rw [← mul_assoc, hz, Rat.cast_intCast]
    exact cp_norm_int_le_one ..
  have hdet := PadTrace.dual_norm hd
  have h₁ : 0 < ‖(discr K : Cp p)‖ := norm_pos_iff.mpr (by exact_mod_cast discr_ne_zero K)
  have h₂ : 0 < ‖(Algebra.norm ℚ (x*y) : Cp p)‖ := norm_pos_iff.mpr (Rat.cast_ne_zero.mpr
    (Algebra.norm_ne_zero_iff.mpr (mul_ne_zero hne hy)))
  have hlog := log_nonpos (mul_pos h₁ h₂).le hdet
  rw [log_mul h₁.ne' h₂.ne'] at hlog
  rw [neg_mul, diffLog, mul_div_cancel₀ _ (deg_cast_pos K).ne', neg_neg]
  apply le_trans (le_neg_iff_add_nonpos_right.mpr hlog)
  rw [← sum_log_norm_embeddings, ← Finset.sum_neg_distrib]
  refine (Finset.sum_congr rfl (fun v _ => ?_)).le
  rw [map_mul, norm_mul, he, log_mul (exp_pos _).ne'
      (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hy)), log_exp]
  rw [Divisor.sub_apply, Divisor.neg_apply, Divisor.prin_apply, Place.fin_abs]
  ring

lemma arch_min {a : Divisor K} {x : K} (hx : x ≠ 0) (h : Healthy a x) :
    ∃ σ : Arch K, exp (-a.deg - rdLog K) ≤ exp (-a (.arch σ)) * ‖σ x‖ := by
  let d := a - Divisor.prin x
  obtain ⟨s,hs⟩ := out_finset ((cofinite_unram K).and
    ((cofinite_finPlace _).mp ((cofinite_place _).mp d.cofinite)))
  have hsum := Finset.sum_le_sum (s := s) fun p _ => h p
  rw [← Finset.mul_sum, ← rdLog_sum s (fun p hp => (hs p hp).1)] at hsum
  have hdeg := psum_finite (f := d.val) s (fun p hp => (hs p hp).2)
  unfold d at hdeg
  rw [← Divisor.deg_def, Divisor.deg_sub, Divisor.deg_prin, sub_zero,
    eq_div_iff (deg_cast_pos K).ne'] at hdeg
  have hav : ∑ σ, d (.arch σ) ≤ ∑ _σ : Arch K, (a.deg + rdLog K) := by
    rw [Finset.sum_const, Finset.card_univ, card_arch, nsmul_eq_mul]
    unfold d; linarith
  obtain ⟨σ,_,hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hav
  rw [show d = a - Divisor.prin x from rfl, Divisor.sub_apply, Divisor.prin_apply, Place.arch_abs] at hσ
  use σ
  rw [← exp_log (norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)), ← exp_add, exp_le_exp]
  linarith

end AdFrame
end OAI.NumberTheory.RankCircuits
