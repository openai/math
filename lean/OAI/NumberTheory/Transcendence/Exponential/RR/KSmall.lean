module

import Mathlib.FieldTheory.Galois.Infinite
public import OAI.NumberTheory.Transcendence.Exponential.RR.KSpanCost
public import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.Arith.Geometry.MinimaBasic
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Absolute
import OAI.NumberTheory.Transcendence.Curves.RCost.StandardDetection
import OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteLaws
import OAI.NumberTheory.Transcendence.Arith.Gauge.Exact
import OAI.NumberTheory.Transcendence.Arith.Gauge.Pivot
-- Prefer the direct module structures for faster instance search.
attribute [local instance 2000] Semiring.toModule instSMulOfMul Pi.Function.module Pi.instSMul Submodule.module
/-!
# Low vectors from geometric determinant cost
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Curves


open Arith Real Module Gauge

variable {V J : Type} [AddCommGroup V] [Module qbar V]
variable [Fintype J] [Nonempty J]

section Min

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [MinkowskiLaws.{0,0}]


omit [MinkowskiLaws.{0,0}] in
lemma sup_take (w : Place K) (y : J → K) :
    ∃ j, Gauge.sup w y = w.abv (y j) := by
  obtain ⟨j,-,h⟩ := Finset.univ.exists_max_image (fun j => w.abv (y j)) Finset.univ_nonempty
  exact ⟨j, (ciSup_le (fun i => h i (Finset.mem_univ _))).antisymm
    (le_ciSup (Set.finite_range (fun i => w.abv (y i))).bddAbove j)⟩

lemma low_basis (f : (Fin n → K) →ₗ[K] (J → K)) (hf : Function.Injective f) :
    ∃ (b : Basis (Fin n) K (Fin n → K)) (t : Fin n → ℝ),
      (∀ i, 0 ≤ t i) ∧
      ∑ i, t i ≤ cost (fun w : Place K => test w f) +
        n * (2 * fieldLoss K + 4 * log (n+1)) ∧
      ∀ i j w, w.abv (f (b i) j) ≤ exp (arch (w : Place K) (t i)) := by
  let g w := test (w : Place K) f
  have hg : Good g := good_test hf
  have hr : Rounds g (fun _ => 0) := by
    refine ⟨light_zero,fun _ => le_rfl,fun w _ x => ?_⟩
    obtain ⟨i,h⟩ := sup_take w (f x)
    rw [exp_zero,one_mul]
    exact ⟨_,h.le,h.ge⟩
  have rn : finrank K (Fin n → K) = n := by simp
  obtain ⟨b,-,hb⟩ := (MinkowskiLaws.discrete hg).exists_basis rn
  choose a ha sm using fun i => MinkowskiLaws.represent hg hr (b i)
  simp only [mean_zero, add_zero] at sm
  refine ⟨b.unitsSMul (fun i => Units.mk0 _ (ha i)), fun i => Gauge.height g (b i) + fieldLoss K,
    fun i => add_nonneg (height_test_nonneg f _) (by linarith [fieldLoss_ge K]), ?_, ?_⟩
  · simp_rw [Finset.sum_add_distrib,hb]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Fin.sum_univ_eq_sum_range]
    have h := (MinkowskiLaws.sum_minHeight hg hr).2
    rw [rn,loss,mean_zero] at h
    change (∑ i ∈ Finset.range n, minHeight g i) + _ ≤ cost g + _
    linarith
  · intro i j w
    rw [Basis.unitsSMul_apply]
    exact (le_test w f _ j).trans (sm i w)

end Min

variable {k : Type} [Field k] [NumberField k] [Algebra k qbar]
  (F : IntermediateField k qbar) [NumberField F]
  (f : V →ₗ[qbar] (J → qbar)) {n : ℕ} (b : Basis (Fin n) qbar V)

@[expose] public def Tiny (t : ℝ) (x : qbar) : Prop :=
  ∀ v : Emb qbar, v.abv x ≤ exp (arch v t)

local notation "ι" => algebraMap k qbar

abbrev pinch (v : Emb qbar) : Place F := (v.comap (algebraMap F qbar)).place

omit [NumberField k] in
lemma pinch_mean {g : Place F → ℝ} {m} (h : HasMean g m) :
    HasMean (fun v => g (pinch F v)) m :=
  ⟨Emb.light_comp_place _ _ h.light,(Emb.mean_comp_place _ _ h.light).trans h.eq⟩

omit [NumberField k] in
lemma pinch_abv (v : Emb qbar) (x : F) : (pinch F v).abv x = v.abv x := by simp [pinch]

omit [NumberField k] in
lemma compare (hf : Function.Injective f)
    (p : (Fin n → F) →ₗ[F] (J → F)) (hp : Function.Injective p)
    (h : ∀ i j, f (b i) j = p (Pi.basisFun F _ i) j) :
    cost (fun w : Place F => test w p) ≤
      cost (fun v : Emb qbar => test v f) + n * log n := by
  let a := Pi.basisFun F (Fin n)
  have := Module.Finite.of_basis b
  have gp := good_test (P := Place F) hp
  refine (pinch_mean F (gp.hasMean_logDet a)).le
    (((good_test hf).hasMean_logDet b).add ((hasMean_arch _).const_mul _)) fun v => ?_
  have ht := RCost.BoundsArithmetic.compare_tests (gp.isGauge (pinch F v)) a b
    (algebraMap F qbar) (w := v) (fun x => (pinch_abv F v x).symm) 0 0 (g' := test v f)
  simp only [exp_zero, one_mul, zero_add] at ht
  refine ht fun x => ?_
  obtain ⟨j,hj⟩ := sup_take (pinch F v) (p x)
  exact ⟨(LinearMap.proj j).comp p, (LinearMap.proj j).comp f, hj.le,
    fun i => h i j, fun y => le_test v f y j⟩

public lemma Tiny.mono {x : qbar} {s t : ℝ} (h : Tiny s x) (le : s ≤ t) : Tiny t x :=
  fun v => (h v).trans (exp_le_exp.mpr (arch_mono _ le))

public lemma Tiny.sum {I : Type} {x : I → qbar} {s : Finset I} {t}
    (h : ∀ i ∈ s, Tiny t (x i)) :
    Tiny (log s.card + t) (∑ i ∈ s, x i) := by
  intro v
  rw [arch_add,exp_add]
  exact (isSeminorm_abv v).sum_bound (by positivity) (fun i hi => h i hi v)

public lemma Tiny.mul {x y : qbar} {s t} (hx : Tiny s x) (hy : Tiny t y) :
    Tiny (s+t) (x*y) := by
  intro v
  rw [map_mul,arch_add,exp_add]
  exact mul_le_mul (hx v) (hy v) (v.abv.nonneg _) (exp_pos _).le

omit [NumberField k] in
lemma tiny_of_place (σ : F →ₐ[k] qbar) (x : F) {t : ℝ}
    (h : ∀ w : Place F, w.abv x ≤ exp (arch w t)) :
    Tiny t (σ x) := by
  intro v
  simpa [arch,Place.IsInf] using h (Emb.place (v.comap σ.toRingHom))

open NumberField

section
variable [FiniteDimensional k F]

lemma multipliers :
    ∃ d : Basis (Fin (finrank k F)) k F,
      ∀ i, ∀ w : Place F, w.abv (d i) ≤ exp (arch w (log 64 + log (rootDiscr F))) := by
  obtain ⟨a,ha⟩ := SpanCost.small_basis F
  have hs : ⊤ ≤ Submodule.span k (Set.range a) := fun x _ =>
    (Submodule.span_le_restrictScalars ℚ k (Set.range a)) (by rw [a.span_eq]; trivial)
  let d := Basis.ofSpan hs
  refine ⟨d.reindex (d.indexEquiv (finBasis k F)), fun i w => ?_⟩
  rw [Basis.reindex_apply]
  suffices ∀ j, w.abv (d j) ≤ exp (arch w (log 64 + log (rootDiscr F))) from this _
  intro j
  obtain ⟨l,hl⟩ := Basis.ofSpan_subset hs (Set.mem_range_self j)
  rw [← hl]
  have := SpanCost.root_one_le F
  cases w with
  | fin w =>
    simpa [arch] using (FinPlace.isIntegral_iff _).mp (ha l).1 w
  | inf w =>
    rw [arch_eq (by simp),exp_add,exp_log (by positivity),exp_log (by positivity)]
    exact (ha l).2 w

omit [Fintype J] [Nonempty J]
lemma testing_trace (eqv : ∀ τ : qbar →ₐ[k] qbar, ∀ j,
      ∃ l, ∀ i, τ (f (b i) l) = f (b i) j)
    {u : Fin n → F} {t : ℝ} {z : J → F}
    (hz : ∀ j, (∑ i, (u i : qbar) * f (b i) j) = z j)
    (ht : ∀ j (w : Place F), w.abv (z j) ≤ exp (arch w t))
    (m : F) {r} (hm : ∀ w : Place F, w.abv m ≤ exp (arch w r))
    (j : J) :
    Tiny (log (finrank ℚ F) + (t+r))
      (f (∑ i, ι (Algebra.trace k F (u i * m)) • b i) j) := by
  have : Algebra.IsAlgebraic k qbar := .extendScalars (algebraMap ℚ k).injective
  have : IsAlgClosure k qbar := ⟨inferInstance,inferInstance⟩
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    trace_eq_sum_embeddings,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Tiny.sum (t := t+r) (fun σ _ => ?_)).mono ?_
  swap
  · rw [Finset.card_univ]
    have : Nonempty (F →ₐ[k] qbar) := ⟨F.val⟩
    gcongr
    simpa [Nat.card_eq_fintype_card] using
      (card_algHom_le_finrank k F qbar).trans (show finrank k F ≤ finrank ℚ F by
        rw [← finrank_mul_finrank ℚ k F]
        exact Nat.le_mul_of_pos_left _ finrank_pos)
  · let τ := σ.liftNormal qbar
    have lift (x : F) : τ x = σ x := σ.liftNormal_commutes ..
    obtain ⟨l,e⟩ := eqv τ j
    have mult : σ (z l) * σ m = ∑ x, σ (u x * m) * f (b x) j := by
      rw [← lift (z l), ← hz, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by
        rw [map_mul,lift,e,map_mul,mul_right_comm]
    rw [← mult]
    exact (tiny_of_place F σ _ (ht l)).mul (tiny_of_place F σ m hm)

lemma descend (eqv : ∀ τ : qbar →ₐ[k] qbar, ∀ j,
      ∃ l, ∀ i, τ (f (b i) l) = f (b i) j)
    {u : Fin n → F} {t : ℝ} {z : J → F}
    (hz : ∀ j, (∑ i, (u i : qbar) * f (b i) j) = z j)
    (ht : ∀ j (w : Place F), w.abv (z j) ≤ exp (arch w t))
    {S : Submodule qbar V}
    (h : ∀ c : Fin n → k,
      (∀ j, Tiny (log (finrank ℚ F) + (t + (log 64 + log (rootDiscr F))))
        (f (∑ i, ι (c i) • b i) j)) →
      ∑ i, ι (c i) • b i ∈ S) :
    ∑ i, (u i : qbar) • b i ∈ S := by
  obtain ⟨d,hd⟩ := multipliers F
  have hu (i) : (u i : qbar) =
      ∑ j, (d.traceDual j : qbar) * ι (Algebra.trace k F (u i * d j)) := by
    refine (congrArg (algebraMap F qbar) (d.traceDual.sum_repr (u i)).symm).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [Basis.traceDual_repr_apply,Algebra.traceForm_apply,Algebra.smul_def,
        map_mul, ← IsScalarTower.algebraMap_apply,mul_comm]
      rfl
  simp_rw [hu, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine S.sum_mem (fun j _ => ?_)
  rw [← Finset.smul_sum]
  exact S.smul_mem _ (h _ (testing_trace F f b eqv hz ht _ (hd j)))

end

omit [NumberField k] [NumberField F] in
lemma span (a : Basis (Fin n) F (Fin n → F)) :
    Submodule.span qbar (Set.range (fun j => ∑ i, (a j i : qbar) • b i)) = ⊤ := by
  rw [eq_top_iff, ← b.span_eq,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  let e : Fin n → F := Pi.single j 1
  have : b j = ∑ i, (e i : qbar) • b i := by
    rw [Finset.sum_eq_single j]
    · simp [e]
    · intro i _ ne; simp [e,ne]
    · simp
  rw [this,← a.sum_repr e]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,IntermediateField.coe_sum,
    IntermediateField.coe_mul, Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self m))

lemma defect [FiniteDimensional qbar V]
    {x : Fin n → V} (hx : LinearIndependent qbar x)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    {S : Submodule qbar V} {H : ℝ} (hH : 0 ≤ H)
    (mem : ∀ i, t i ≤ H → x i ∈ S) :
    (n - (finrank qbar S : ℝ)) * H ≤ ∑ i, t i := by
  let s := Finset.univ.filter (fun i => t i ≤ H)
  have h : LinearIndependent qbar (fun i : s =>
      (⟨x i,mem i (Finset.mem_filter.mp i.property).2⟩ : S)) :=
    .of_comp S.subtype (hx.comp _ Subtype.val_injective)
  have le := h.fintype_card_le_finrank
  rw [Fintype.card_coe] at le
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ sᶜ) (fun i _ _ => ht i))
  refine le_trans ?_ (Finset.sum_le_sum (f := fun _ => H)
    (fun i hi => le_of_not_ge fun he => Finset.mem_compl.mp hi
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)))
  rw [Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr ?_) hH
  exact_mod_cast (s.card_add_card_compl.trans (Fintype.card_fin _)).ge.trans
    (Nat.add_le_add_right le _)

omit [Fintype J] [Nonempty J] [NumberField k] [NumberField F] in
lemma matrix (hf : Function.Injective f)
    (hb : ∀ i j, f (b i) j ∈ F) :
    ∃ p : (Fin n → F) →ₗ[F] (J → F),
      Function.Injective p ∧ (∀ i j, f (b i) j = p (Pi.basisFun F _ i) j) ∧
      (∀ u j, (∑ i, (u i : qbar) * f (b i) j) = p u j) := by
  let N (i) (j) : F := ⟨_,hb i j⟩
  let p : (Fin n → F) →ₗ[F] (J → F) := {
    toFun u j := ∑ i, u i * N i j
    map_add' u v := by
      ext j
      simp [add_mul, Finset.sum_add_distrib]
    map_smul' a u := by
      ext j
      simp [Finset.mul_sum, mul_assoc] }
  have val (u : Fin n → F) j :
      (∑ i, (u i : qbar) * f (b i) j) = p u j := by
    simp [p,N]
  refine ⟨p, (injective_iff_map_eq_zero p).mpr ?_, fun i j => ?_, val⟩
  · intro u hu
    have e : (∑ i, (u i : qbar) • b i) = 0 := by
      apply hf
      funext j
      simp [val,hu]
    exact funext fun i => Subtype.ext
      (Fintype.linearIndependent_iff.mp b.linearIndependent _ e i)
  · rw [← val, Pi.basisFun_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp

/-- Defecture of short rational vectors. F can be an extension: its loss
enters via degree and root-discriminant. -/
public theorem low [MinkowskiLaws.{0,0}]
    (hf : Function.Injective f) (hb : ∀ i j, f (b i) j ∈ F)
    (eqv : ∀ τ : qbar →ₐ[k] qbar, ∀ j, ∃ l, ∀ i, τ (f (b i) l) = f (b i) j)
    {B H : ℝ} (hd : log (finrank ℚ F) ≤ B) (hr : log (rootDiscr F) ≤ B)
    (hH : 0 ≤ H) {S : Submodule qbar V}
    (h : ∀ c : Fin n → k,
      (∀ j, Tiny H (f (∑ i, ι (c i) • b i) j)) →
      ∑ i, ι (c i) • b i ∈ S) :
    (n - (finrank qbar S : ℝ)) * H ≤
      cost (fun v : Emb qbar => test v f) + n * (400 + 8 * B + 5 * log (n+1)) := by
  have := Module.Finite.of_basis b
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ _ _
  obtain ⟨p,hp,pb,val⟩ := matrix F f b hf hb
  obtain ⟨a,t,ht,total,ha⟩ := low_basis p hp
  have li := linearIndependent_of_top_le_span_of_card_eq_finrank
    (span F b a).ge (finrank_eq_card_basis b).symm
  let R := log 64 + log (rootDiscr F)
  let D := log (finrank ℚ F)
  have r0 : 0 ≤ R := add_nonneg (by positivity) (log_nonneg (SpanCost.root_one_le F))
  have d0 : 0 ≤ D := log_nonneg (by exact_mod_cast finrank_pos)
  refine (defect li (fun i => D + (t i + R))
    (fun i => add_nonneg d0 (add_nonneg (ht i) r0)) hH
    (fun i le => descend F f b eqv (val _) (ha i) (fun c hc => h c
      (fun j => (hc j).mono le)))).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hl : log n ≤ log (n+1) := by
    rcases n.eq_zero_or_pos with hn|hn
    · simp [hn]
    · exact log_le_log (by positivity) (by simp)
  have fee : D + (2 * fieldLoss F + 4 * log (n+1)) + log n + R ≤
      400 + 8 * B + 5 * log (n+1) := by
    unfold D R
    linarith only [hl,SpanCost.fieldLoss_le F,hd,hr,
      log_le_sub_one_of_pos (show (0:ℝ) < 64 by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg n),total,
    compare F f b hf p hp pb]
end OAI.NumberTheory.Transcendence.Exponential.RR.K

/-!
## Low vectors satisfying low linear constraints
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K



open Arith Real Module Gauge

variable {I J : Type} [Fintype I] [DecidableEq I] [Finite J]
  (p : (I → qbar) →ₗ[qbar] (J → qbar))

local notation "P" => Emb qbar

lemma op {t : ℝ} (hp : ∀ i j, Tiny t (p (Pi.single i 1) j))
    (v : P) (x : I → qbar) :
    Gauge.sup v (p x) ≤ exp (arch v (log (Fintype.card I) + t)) * Gauge.sup v x := by
  have e : x = ∑ i, x i • Pi.single i 1 := by ext; simp [Pi.single_apply]
  rw [arch_add,exp_add,mul_assoc,← Finset.card_univ]
  conv_lhs => rw [e,map_sum]
  refine (good_sup.seminorm v).sum_bound
    (mul_nonneg (exp_pos _).le (sup_nonneg ..)) ?_
  intro i _
  rw [map_smul,(good_sup.seminorm v).smul,mul_comm]
  exact mul_le_mul (sup_le (exp_pos _).le (fun j => hp i j v)) (le_sup ..)
    ((abv v).nonneg _) (exp_pos _).le


lemma natlog_mono {n m : ℕ} (h : n ≤ m) : log n ≤ log m := by
  rcases n.eq_zero_or_pos with hn|hn
  · rcases m.eq_zero_or_pos with hm|hm
    · simp [hn,hm]
    · simpa [hn] using log_nonneg (x := m) (by exact_mod_cast hm)
  · exact log_le_log (by positivity) (by exact_mod_cast h)

lemma cost_cut {t : ℝ} (ht : 0 ≤ t) (hp : ∀ i j, Tiny t (p (Pi.single i 1) j)) :
    cost (fun v : P => test v (LinearMap.ker p).subtype) ≤
      Fintype.card I * (t + 2 * log (Fintype.card I)) := by
  let N := Fintype.card I
  let S := LinearMap.range p
  have h := (good_sup («P» := P)).le_cost_of_surjective (good_test S.subtype_injective)
    p.surjective_rangeRestrict (Laws.light_arch (log N + t)) (op p hp)
  rw [LinearMap.ker_rangeRestrict,Laws.mean_arch,finrank_fintype_fun_eq_card] at h
  have e : finrank qbar S + finrank qbar (LinearMap.ker p) = N :=
    p.finrank_range_add_finrank_ker.trans (finrank_fintype_fun_eq_card ..)
  have e' : (N : ℝ) = (finrank qbar S : ℝ) + finrank qbar (LinearMap.ker p) := by
    exact_mod_cast e.symm
  have low := cost_test_lower («P» := P) S.subtype_injective
  have high := cost_sup_le_zero («P» := P) (ι := I)
  change cost (fun v : P => fun x : LinearMap.ker p => Gauge.sup v x.val) ≤
    (N : ℝ) * (t + 2 * log N)
  conv_rhs => lhs; rw [e']
  change _ ≤ _ + (finrank qbar (LinearMap.ker p) : ℝ) * log N + _ at h
  linarith only [low,high,h,
    mul_le_mul_of_nonneg_left (natlog_mono (show finrank qbar S ≤ N by omega))
      (Nat.cast_nonneg (finrank qbar S) (α := ℝ)),
    mul_nonneg (Nat.cast_nonneg (finrank qbar (LinearMap.ker p)) (α := ℝ))
      (show 0 ≤ log N + t by
        simpa using add_nonneg (by simpa using natlog_mono (Nat.zero_le N)) ht)]

variable {k : Type} [Field k] [NumberField k] [Algebra k qbar]

local notation "ι" => algebraMap k qbar

omit [DecidableEq I] in
lemma pivot (S : Submodule qbar (I → qbar))
    (h : ∀ τ : Gal(qbar/k), ∀ x ∈ S, τ ∘ x ∈ S) :
    ∃ b : Basis (Fin (finrank qbar S)) qbar S, ∀ i j, (b i).val j ∈ Set.range ι := by
  have : Algebra.IsAlgebraic k qbar := .extendScalars (algebraMap ℚ k).injective
  have : IsAlgClosure k qbar := ⟨inferInstance,inferInstance⟩
  obtain ⟨b,hb⟩ := exists_pivot (finBasis qbar S) S.subtype_injective
  refine ⟨b, fun i j => (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun τ => ?_⟩
  let x : S := ⟨_,h τ _ (b i).property⟩
  have e : x = b i := b.ext_elem fun m => by
    obtain ⟨l,hl⟩ := hb m
    rw [← hl]
    change τ (S.subtype (b i) l) = _
    rw [hl,Basis.repr_self_apply]
    split <;> simp
  exact congrArg (fun y : S => y.val j) e

public theorem cut [MinkowskiLaws.{0,0}] [Nonempty I]
    (F : IntermediateField k qbar) [NumberField F] {B : ℝ} (hB : 0 ≤ B)
    (hd : log (finrank ℚ F) ≤ B)
    (hr : log (NumberField.rootDiscr F) ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (hp : ∀ i j, Tiny t (p (Pi.single i 1) j))
    (stable : ∀ τ : Gal(qbar/k), ∀ x, p x = 0 → p (τ ∘ x) = 0)
    {H : ℝ} (hH : 0 ≤ H) {S : Submodule qbar (LinearMap.ker p)}
    (h : ∀ x : LinearMap.ker p,
      (∃ c : I → k, ι ∘ c = x.val) → (∀ i, Tiny H (x.val i)) → x ∈ S) :
    ((finrank qbar (LinearMap.ker p) : ℝ) - finrank qbar S) * H ≤
      Fintype.card I * (400 + 8 * B + t + 7 * log (Fintype.card I + 1)) := by
  obtain ⟨b,hb⟩ := pivot (LinearMap.ker p) stable
  choose y hy using hb
  change ∀ i j, ι (y i j) = (LinearMap.ker p).subtype (b i) j at hy
  refine (low F _ b (LinearMap.ker p).subtype_injective
    (fun i j => by rw [← hy]; exact F.algebraMap_mem _)
    (fun τ j => ⟨j,fun i => by rw [← hy,τ.commutes]⟩)
    hd hr hH (fun c => h _ ⟨fun j => ∑ i, c i * y i j, ?_⟩)).trans ?_
  · funext j
    change _ = (LinearMap.ker p).subtype _ j
    simp only [Function.comp_apply,map_sum,map_mul,map_smul,hy,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  · set N := Fintype.card I
    have le : finrank qbar (LinearMap.ker p) ≤ N :=
      (LinearMap.ker p).finrank_le.trans (finrank_fintype_fun_eq_card ..).le
    have : 0 < (N : ℝ) := by positivity
    calc
      _ ≤ N * (t + 2 * log (N+1)) + N * (400 + 8 * B + 5 * log (N+1)) := by
        apply add_le_add
        · refine (cost_cut p ht hp).trans ?_
          gcongr
          simp [N]
        · gcongr
          exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (log_nonneg (by simp)))
      _ = _ := by ring

end OAI.NumberTheory.Transcendence.Exponential.RR.K
