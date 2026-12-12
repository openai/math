module

public import OAI.NumberTheory.Transcendence.TateAlgebra.Points
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Filtration

/-!
# Finite-dimensional tests

Maps from T or W to finite-dimensional algebras are continuous. By
division we can prove this without much fuss even for W.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

open Filter Topology

universe u

variable {K : Type*} {A : Type u} [CommRing A]

section

variable [Field K] [Algebra K A]

lemma finite_pow [IsNoetherianRing A] (m : Ideal A)
    [FiniteDimensional K (A ⧸ m)] (n : ℕ) :
    FiniteDimensional K (A ⧸ m ^ n) := by
  by_cases hn : n = 0
  · rw [hn, pow_zero, Ideal.one_eq_top]
    infer_instance
  have h := Ideal.pow_le_self (I := m) hn
  refine Module.finite_of_surjective_of_ker_le_nilradical
    (Ideal.Quotient.factorₐ K h) (Ideal.Quotient.factor_surjective h) ?_
    (IsNoetherian.noetherian _)
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp hx
  exact mem_nilradical.mpr ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha _)⟩

lemma finite_test [IsNoetherianRing A] (h : ∀ m : Ideal A, m.IsMaximal →
    FiniteDimensional K (A ⧸ m)) {x y : A}
    (eq : ∀ {D : Type u} [CommRing D] [Algebra K D] [FiniteDimensional K D]
      (f : A →ₐ[K] D) (l : D →ₗ[K] K), l (f x) = l (f y)) : x = y := by
  rw [← sub_eq_zero]
  by_contra hz
  let ann := LinearMap.ker (LinearMap.mulRight A (x - y))
  have proper : ann ≠ ⊤ := by
    intro e
    have : 1 ∈ ann := e.symm ▸ Submodule.mem_top
    exact hz (by simpa [ann] using this)
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal ann proper
  have := h m hm
  have mem (n : ℕ) : x - y ∈ m ^ n := by
    have := finite_pow (K := K) m n
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact (Module.Free.chooseBasis K _).ext_elem (fun i => eq
      (Ideal.Quotient.mkₐ K _) ((Module.Free.chooseBasis K _).coord i))
  obtain ⟨⟨r,hr⟩,he⟩ := (m.mem_iInf_smul_pow_eq_bot_iff (x - y)).mp (by simpa using mem)
  have e : 1 - r ∈ ann := by
    change r * (x - y) = x - y at he
    simp [ann, sub_mul, he]
  exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using add_mem (le e) hr))

end

variable {R S : Type*} [NontriviallyNormedField K] [Algebra K A]

section

variable [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  [TopologicalSpace R] [TopologicalSpace S]

/-- Continuity on finite tests (scalarized). -/
def TestsContinuous (K : Type*) (R : Type*) [NontriviallyNormedField K]
    [CommRing R] [Algebra K R] [TopologicalSpace R] : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra K A] [FiniteDimensional K A]
    (p : R →ₐ[K] A) (l : A →ₗ[K] K), Continuous (fun x => l (p x))

lemma move_cont (e : R ≃ₐ[K] S) (ce : Continuous e)
    (p : R →ₐ[K] A) (l : A →ₗ[K] K)
    (h : Continuous (fun x => l ((p.comp e.symm.toAlgHom) x))) :
    Continuous (fun x => l (p x)) := by
  simpa [Function.comp_def] using h.comp ce

lemma TestsContinuous.move (h : TestsContinuous.{u} K R)
    (e : S ≃ₐ[K] R) (ce : Continuous e) :
    TestsContinuous.{u} K S :=
  fun _ _ _ _ p l => move_cont e ce p l (h _ _ l)

end

section

variable [NormedCommRing R] [NormedCommRing S] [NormedAlgebra K R] [NormedAlgebra K S]

lemma TestsContinuous.empty [CompleteSpace K] [FiniteDimensional K R] :
    TestsContinuous.{u} K R := by
  intro A _ _ _ p l
  exact (l.comp p.toLinearMap).continuous_of_finiteDimensional

lemma TestsContinuous.of_empty [CompleteSpace K] (e : K ≃ₐ[K] R) :
    TestsContinuous.{u} K R := by
  have := Module.Finite.equiv e.toLinearEquiv
  exact empty (K := K) (R := R)

lemma TestsContinuous.by_division [FiniteDimensional K A] (h : TestsContinuous.{u} K R)
    (p : S →ₐ[K] A) (l : A →ₗ[K] K) (incl : R →ₐ[K] S)
    (f : S) (hf : p f = 0) (d : ℕ) (v : ℕ → S)
    (C : ℝ)
    (lift : ∀ x : S, ∃ q, ∃ b : ℕ → R,
      x = f * q + ∑ i ∈ Finset.range d, v i * incl (b i) ∧
      ∀ i, ‖b i‖ ≤ C * ‖x‖) :
    Continuous (fun x => l (p x)) := by
  let L (i) := l.comp (LinearMap.mulLeft K (p (v i)))
  let P (i) : R →L[K] K :=
    ⟨(L i).comp (p.comp incl).toLinearMap, h _ (p.comp incl) (L i)⟩
  let B := ∑ i ∈ Finset.range d, ‖P i‖ * C
  refine ((l.comp p.toLinearMap).mkContinuous B (fun x => ?_)).continuous
  obtain ⟨q,b,e,hb⟩ := lift x
  change ‖l (p x)‖ ≤ _
  nth_rw 1 [e]
  rw [map_add,map_mul,hf,zero_mul,zero_add]
  simp only [map_sum,map_mul, B, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_assoc]
  exact ((P i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))

end

variable [IsUltrametricDist K] [CompleteSpace K] {ι : Type*} [FiniteDimensional K A]

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma ker_exists [CommRing R] [Algebra K R] (p : R →ₐ[K] A) (x : R) (hx : Transcendental K x) :
    ∃ f, f ≠ 0 ∧ p f = 0 := by
  obtain ⟨g,hg,e⟩ := (IsIntegral.of_finite K (p x)).isAlgebraic
  exact ⟨Polynomial.aeval x g, fun h => hx ⟨_,hg,h⟩, by rw [← Polynomial.aeval_algHom_apply, e]⟩

lemma W.trans_var (i : ι) : Transcendental K (X i : W ι K) := by
  rintro ⟨g,hg,e⟩
  have hi : {a : K | ‖a‖ < 1}.Infinite := by
    exact infinite_of_mem_nhds 0 ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simp))
  apply hg
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine hi.mono fun a ha => ?_
  have h : ∀ (_ : ι), ‖a‖ ≤ 1 := fun _ => le_of_lt ha
  have := congrArg (eval h) e
  rw [← Polynomial.aeval_algHom_apply, eval_X] at this
  simpa using this

lemma W.kill_dominant [Finite ι] (p : W (Option ι) K →ₐ[K] A) :
    ∃ (m : Option ι → ℕ) (d : ℕ) (f : W (Option ι) K), Dominant f d ∧
      p ((Shear.equiv m).symm f) = 0 := by
  obtain ⟨g,hg,h⟩ := ker_exists p _ (trans_var none)
  obtain ⟨m,b,d,e⟩ := exists_shear hg
  exact ⟨m,d,_,e,by rw [map_smul, map_smul, AlgEquiv.symm_apply_apply,h, smul_zero]⟩

lemma T.decomp_replace {r : Radius} (hr : 1 ≤ r) (d) (f z : T (Option ι) K r) :
    ∃ q, ∃ b : ℕ → T ι K r,
      replaceLead d f z = f * q + ∑ i ∈ Finset.range d, X none ^ i * rename some (b i) ∧
        ∀ i, ‖b i‖ ≤ ‖z‖ := by
  refine ⟨shift d z, fun i => nth i z, ?_, fun i => (norm_lift_le (nth_bound i) z).trans ?_⟩
  · unfold replaceLead
    nth_rw 1 [decompose d z]
    rw [sub_mul]; abel
  · exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hr))

lemma W.testsContinuous [Finite ι] : TestsContinuous.{u} K (W ι K) := by
  refine varInduction ?_ ?_ ?_ ι
  · intro α β _ _ e h
    exact h.move (renameEquiv e.symm) (continuous_rename _)
  · exact .of_empty emptyEquiv
  intro ι _ ih A _ _ _ p l
  obtain ⟨m,d,f,hf,h⟩ := kill_dominant p
  refine move_cont (Shear.equiv m) (continuous_bind (Shear.pos_bound m)) p l ?_
  refine ih.by_division _ _ (rename some) f h d (fun i => X none ^ i) 2 (fun g => ?_)
  by_cases hg : g = 0
  · exact ⟨0, fun _ => 0, by simp [hg]⟩
  obtain ⟨r,⟨hr,F,rfl,hF⟩,_,G,rfl,hG⟩ :=
    (hf.and (eventually_norm g (by linarith [norm_pos_iff.mpr hg] : ‖g‖ < 2*‖g‖))).exists
  obtain ⟨z,hz,rfl⟩ := T.strict d hF G
  obtain ⟨q,b,e,hb⟩ := T.decomp_replace hr.le d F z
  refine ⟨toW hr q, fun i => toW hr (b i), ?_, fun i =>
    (norm_toW_le hr _).trans (((hb i).trans hz).trans hG)⟩
  simp only [e,map_add,map_mul,map_sum,map_pow,toW_X,rename_toW]

lemma T.testsContinuous [Finite ι] : TestsContinuous.{u} K (T ι K 1) := by
  refine W.varInduction ?_ ?_ ?_ ι
  · intro α β _ _ e h
    exact h.move (renameEquiv e.symm) (continuous_rename _)
  · exact .of_empty emptyEquiv

  intro ι _ ih A _ _ _ p l
  obtain ⟨m,d,f,hf,h⟩ := W.kill_dominant (p.comp W.incl)
  refine move_cont (shear m) (continuous_eval (W.incl_bound (Shear.pos_bound m))) p l ?_
  have surj := perturb d hf (W.incl f) (by norm_num)
  let R := T (Option ι) K 1
  let L : R →L[K] R :=
    { toFun := replaceLead d (W.incl f)
      map_add' := by intros; simp only [replaceLead,map_add,mul_add]; abel
      map_smul' := by intros; simp [replaceLead,smul_add]
      cont := by unfold replaceLead; fun_prop }
  obtain ⟨C,_,lift⟩ := L.exists_preimage_norm_le surj
  refine ih.by_division _ _ (rename some) (W.incl f) ?_ d (fun i => X none ^ i) C (fun g => ?_)
  · change p ((shear m).symm (W.incl f)) = 0
    have e : (shear m).symm (W.incl f) = W.incl ((Shear.equiv m).symm f) :=
      comp_bind (Shear.neg_bound m) f
    rw [e]
    exact h
  · obtain ⟨z,rfl,hz⟩ := lift g
    obtain ⟨q,b,e,hb⟩ := decomp_replace le_rfl d (W.incl f) z
    exact ⟨q,b,e,fun i => (hb i).trans hz⟩

end OAI.NumberTheory.Transcendence.TateAlgebra
