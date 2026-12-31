module

public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.GaussianDefs

import OAI.NumberTheory.Langlands.GaussianPair
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Exponential moment of a path join

E(up-to-budget) for a Gaussian path of scores. The sharp cost
per unit length is the mean positive part of a standard Gaussian.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mesh

open Real ProbabilityTheory _root_.MeasureTheory


private lemma tail_gap (a b d : ℝ) (hd : 0 ≤ d) (he : a - b = d ^ 2) :
    (gaussianReal a (d ^ 2).toNNReal).real (Set.Ici 0) -
    (gaussianReal b (d ^ 2).toNNReal).real (Set.Ici 0) ≤ d / √(2 * π) := by
  obtain rfl : a = b + d ^ 2 := by linarith
  rcases hd.eq_or_lt with h|h
  · simp [←h]
  rw [←gaussianReal_map_add_const,
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  have he : (fun x : ℝ => x + d ^ 2) ⁻¹' Set.Ici 0 = Set.Ici (-(d^2)) := by
    ext; simp [neg_le_iff_add_nonneg]
  rw [he]
  have der := Gaussian.hasDerivAt_tail b (v := (d ^ 2).toNNReal)
    (by positivity)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (Convex.norm_image_sub_le_of_norm_deriv_le
    (C := (√(2 * π) * d)⁻¹) (fun t _ => (der t).differentiableAt)
    ?_ (convex_univ) (Set.mem_univ _) (Set.mem_univ _)).trans ?_
  swap
  · simp only [sub_zero,norm_neg,norm_eq_abs,abs_of_nonneg (sq_nonneg d)]
    apply le_of_eq
    field_simp
  · intro t _
    rw [(der t).deriv,norm_neg,norm_eq_abs,
      abs_of_nonneg (gaussianPDFReal_nonneg ..),gaussianPDFReal,
      coe_toNNReal _ (sq_nonneg d),sqrt_mul (by positivity),sqrt_sq hd]
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

/-- Deficit for exp of min. -/
lemma tv_min {μ : Measure (ℝ × ℝ)} {v c d : ℝ}
    (h : GaussianPair μ v v c) (hd : 0 ≤ d) (he : d ^ 2 = v + v - 2*c) :
    exp (v/2) * (1 - d / √(2*π)) ≤
      ∫ x, exp (min x.1 x.2) ∂μ := by
  have := h.prob
  let f (x : ℝ × ℝ) := 1*x.1 + (-1)*x.2
  let s := f ⁻¹' Set.Ici 0
  have mf : Measurable f := by unfold f; fun_prop
  have ms : MeasurableSet s := mf measurableSet_Ici
  have lo (a b : ℝ) (e : a ^ 2 * v + b ^ 2 * v + 2*a*b*c = v) :
      (gaussianReal ((a*v+b*c)-(a*c+b*v)) (d^2).toNNReal).real (Set.Ici 0) =
        (∫ x in s, exp (a*x.1+b*x.2) ∂μ) / exp (v/2) := by
    have hh := h.tilted_map_linear a b 1 (-1)
    rw [show 1^2*v+(-1)^2*v+2*1*(-1)*c=d^2 by rw [he]; ring,
      one_mul,neg_one_mul, ←sub_eq_add_neg] at hh
    rw [←hh,map_measureReal_apply mf measurableSet_Ici,Measure.real,
      tilted_apply_eq_ofReal_integral,h.mgf,e,integral_div,ENNReal.toReal_ofReal]
    exact div_nonneg (integral_nonneg (fun _ => (exp_pos _).le)) (exp_pos _).le
  have i1 : Integrable (fun x => exp x.1) μ := by simpa using h.integrable_exp 1 0
  have i2 : Integrable (fun x => exp x.2) μ := by simpa using h.integrable_exp 0 1
  have eq : (fun x : ℝ × ℝ => exp (min x.1 x.2)) =
      fun x => exp x.1 - s.indicator (fun y => exp y.1 - exp y.2) x := by
    ext x
    by_cases h : x ∈ s
    · rw [Set.indicator_of_mem h]
      change 0 ≤ f x at h
      unfold f at h
      rw [min_eq_right (by linarith)]
      ring
    · rw [Set.indicator_of_notMem h,sub_zero]
      change ¬0 ≤ f x at h
      unfold f at h
      rw [min_eq_left (by linarith)]
  have mg : ∫ x, exp x.1 ∂μ = exp (v/2) := by simpa using h.mgf 1 0
  rw [eq,integral_sub i1 ((i1.sub' i2).indicator ms),mg,
    integral_indicator ms,integral_sub (i1.integrableOn) (i2.integrableOn),mul_sub,mul_one,
    sub_le_sub_iff_left, mul_comm,← div_le_iff₀ (exp_pos _),sub_div]
  have t := tail_gap (1*v+0*c-(1*c+0*v)) (0*v+1*c-(0*c+1*v)) d hd (by rw [he]; ring)
  rw [lo 1 0 (by ring),lo 0 1 (by ring)] at t
  simpa using t

/-- Log-normalization convention `budget * exp (v/2)`. -/
structure EBound (μ : Measure ℝ) (v budget : ℝ) : Prop where
  integrable : Integrable exp μ
  bound : ∫ x, exp x ∂μ ≤ exp (v/2) * budget

namespace EBound

lemma mono {μ : Measure ℝ} {v a b : ℝ} (h : EBound μ v a) (le : a ≤ b) :
    EBound μ v b :=
  ⟨h.integrable,h.bound.trans (mul_le_mul_of_nonneg_left le (exp_pos _).le)⟩

lemma nonneg {μ : Measure ℝ} {v a : ℝ} (h : EBound μ v a) : 0 ≤ a :=
  nonneg_of_mul_nonneg_right ((integral_nonneg (fun _ => (exp_pos _).le)).trans h.bound) (exp_pos _)

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {F G : Score L}

private lemma expGrid {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
    {K : Grid Ω L} {f : Ω → ℝ} (hf : K.Realizes F f) :
    (Integrable exp F.law ↔ Integrable (fun x => exp (f x)) K.law) ∧
    ∫ x, exp x ∂F.law = ∫ x, exp (f x) ∂K.law := by
  rw [hf.law]
  exact ⟨integrable_map_measure (by fun_prop) hf.meas.aemeasurable,
    integral_map hf.meas.aemeasurable (by fun_prop)⟩

private lemma monoScore (h : F ≤ G) (hf : Integrable exp F.law) (hg : Integrable exp G.law) :
    ∫ x, exp x ∂F.law ≤ ∫ x, exp x ∂G.law := by
  have w := F.realizes_fst G
  have v := F.realizes_snd G
  rw [(expGrid w).2,(expGrid v).2]
  exact integral_mono_ae ((expGrid w).1.mp hf) ((expGrid v).1.mp hg)
    (((w.le_iff v).mp h).mono fun _ e => exp_le_exp.mpr e)

private lemma valuation (hf : Integrable exp F.law) (hg : Integrable exp G.law) :
    Integrable exp (F ⊓ G).law ∧ Integrable exp (F ⊔ G).law ∧
    (∫ x, exp x ∂(F ⊓ G).law) + (∫ x, exp x ∂(F ⊔ G).law) =
      (∫ x, exp x ∂F.law) + ∫ x, exp x ∂G.law := by
  have w := F.realizes_fst G
  have v := F.realizes_snd G
  rw [(expGrid (w.inf v)).1,(expGrid (w.sup v)).1,
    (expGrid (w.inf v)).2,(expGrid (w.sup v)).2,(expGrid w).2,(expGrid v).2]
  have f := (expGrid w).1.mp hf
  have g := (expGrid v).1.mp hg
  simp_rw [exp_monotone.map_min, exp_monotone.map_max]
  have p : Integrable (fun x => min (exp x.1) (exp x.2)) (F.pairGrid G).law := f.inf g
  have q : Integrable (fun x => max (exp x.1) (exp x.2)) (F.pairGrid G).law := f.sup g
  refine ⟨p,q,?_⟩
  rw [←integral_add p q,←integral_add f g]
  simp [min_add_max]

lemma step {A : Score L} {v c d z : ℝ}
    (hf : EBound F.law v 1) (hg : EBound G.law v 1)
    (h : EBound A.law v z) (hf' : F ≤ A)
    (pair : GaussianPair (F.pairLaw G) v v c)
    (hd : 0 ≤ d) (he : d^2 = v + v - 2*c) :
    EBound (A ⊔ G).law v (z + d / √(2*π)) := by
  obtain ⟨hi,hs,hv⟩ := valuation h.integrable hg.integrable
  have hi' := (valuation hf.integrable hg.integrable).1
  have lo : exp (v/2) * (1 - d / √(2*π)) ≤ ∫ x, exp x ∂(A ⊓ G).law := by
    apply le_trans _ (monoScore (inf_le_inf_right _ hf') hi' hi)
    rw [(expGrid ((F.realizes_fst G).inf (F.realizes_snd G))).2,
      Score.law_pairGrid]
    exact tv_min pair hd he
  refine ⟨hs,?_⟩
  linear_combination h.bound + hg.bound + hv + lo

end EBound

lemma moment_path {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {X : Type*} (F : X → Score L) (s : Finset X) (hn : s.Nonempty)
    (z : X → ℝ) (a b e v : ℝ)
    (hz : ∀ i ∈ s, z i ∈ Set.Icc a b)
    (h1 : ∀ i ∈ s, EBound (F i).law v 1)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, ∃ c d,
      GaussianPair ((F i).pairLaw (F j)) v v c ∧
      0 ≤ d ∧ d ^ 2 = v + v - 2*c ∧ d ≤ |z j - z i| + e) :
    ∃ A, (∀ i ∈ s, F i ≤ A) ∧
      EBound A.law v (1 + (b - a + (s.card-1:ℝ) * e) / √(2*π)) := by
  classical
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
  obtain ⟨j,hj,y⟩ := s.exists_max_image z hn
  rcases (s.erase j).eq_empty_or_nonempty with h0|ht
  · have hs : s = {j} := by rw [← Finset.insert_erase hj,h0]; rfl
    subst s
    refine ⟨F j,by simp,(h1 j hj).mono ?_⟩
    simp only [Finset.card_singleton,Nat.cast_one,sub_self,zero_mul,add_zero]
    have := (hz j hj).1.trans (hz j hj).2
    exact le_add_of_nonneg_right (div_nonneg (by linarith) (by positivity))
  obtain ⟨i,hi,x⟩ := (s.erase j).exists_max_image z ht
  have t := Finset.erase_subset j s
  obtain ⟨A,ha,g⟩ := ih _ (Finset.erase_ssubset hj) ht (z i)
    (fun k hk => ⟨(hz k (t hk)).1, x k hk⟩)
    (fun k hk => h1 k (t hk)) (fun k hk l hl => h2 k (t hk) l (t hl))
  refine ⟨A ⊔ F j, ?_,?_⟩
  · intro k hk
    by_cases e : k = j
    · rw [e]; exact le_sup_right
    · exact le_sup_of_le_left (ha k (Finset.mem_erase.mpr ⟨e,hk⟩))
  obtain ⟨c,d,hp,dp,de,du⟩ := h2 i (t hi) j hj
  apply (EBound.step (h1 i (t hi)) (h1 j hj) g (ha i hi) hp dp de).mono
  rw [abs_of_nonneg (sub_nonneg.mpr (y i (t hi)))] at du
  rw [add_assoc,←add_div,Finset.card_erase_of_mem hj,Nat.cast_sub hn.card_pos,Nat.cast_one]
  gcongr 2
  linear_combination du + (hz j hj).2

lemma EBound.gaussian {v : ℝ} (hv : 0 ≤ v) :
    EBound (gaussianReal 0 v.toNNReal) v 1 where
  integrable := by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v.toNNReal) 1
  bound := by
    apply le_of_eq
    simpa [mgf,coe_toNNReal _ hv] using mgf_gaussianReal
      (p := gaussianReal 0 v.toNNReal) HasLaw.id 1

lemma EBound.add {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {v w a b : ℝ} (f : EBound μ v a) (g : EBound ν w b) :
    EBound ((μ.prod ν).map (fun x => x.1 + x.2)) (v + w) (a*b) where
  integrable := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def,exp_add]
    exact f.integrable.mul_prod g.integrable
  bound := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [exp_add,integral_prod_mul]
    apply le_trans (mul_le_mul f.bound g.bound (integral_nonneg (fun _ => (exp_pos _).le))
      (mul_nonneg (exp_pos _).le f.nonneg))
    rw [add_div,exp_add]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Mesh
