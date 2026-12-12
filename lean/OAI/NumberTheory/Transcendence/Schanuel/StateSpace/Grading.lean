module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Projection

/-!
# Metric and entropic laws for grading (§D6)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

attribute [local instance] proveReading proveSplitLaw

lemma ok_raise_pack {A : StateSpace} {Q K : Type} (q : A Q) (k : A K) (s : ℝ≥0) :
    raise s (q ⊠ k) = A.shift q s ⊠ k :=
  wave_fst s q k

section

variable {A : StateSpace} {Q K : Type}

lemma raise_wave (s : ℝ≥0) (x : A (Q × K)) : raise s x = wave Prod.fst s x := rfl

lemma raise_add (s t : ℝ≥0) (x : A (Q × K)) :
    raise (s+t) x = raise t (raise s x) := by
  have := A.alphabet x
  exact (A.readRay Prod.fst).flow_add s t x

lemma raise_contract (s : ℝ≥0) (x y : A (Q × K)) :
    dist (raise s x) (raise s y) ≤ dist x y := wave_contract Prod.fst s x y

lemma raise_continuous (s : ℝ≥0) : Continuous (raise s : A (Q × K) → _) :=
  (LipschitzWith.of_dist_le_mul (K := 1)
    (by simpa using raise_contract (A := A) (Q := Q) (K := K) s)).continuous

lemma raise_products (s : ℝ≥0) :
    Set.MapsTo (raise s : A (Q × K) → _) products products := by
  rintro _ ⟨q,k,rfl⟩
  rw [ok_raise_pack]
  exact product ..

lemma raise_isometry (s : ℝ≥0) {x y : A (Q × K)} (hx : x ∈ products) (hy : y ∈ products) :
    dist (raise s x) (raise s y) = dist x y := by
  obtain ⟨q,k,rfl⟩ := hx
  obtain ⟨r,l,rfl⟩ := hy
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [ok_raise_pack, ok_raise_pack, sq_pack, sq_pack, dist_shift_shift]

lemma step_product (s : ℝ≥0) (x : A (Q × K)) : gradeStep s x ∈ products := product ..

lemma raise_step (s : ℝ≥0) (x : A (Q × K)) :
    raise s (gradeStep s x) = splitState (raise s x) := by
  rw [gradeStep, ok_raise_pack, shift_shift, neg_add_cancel, shift_zero]
  rfl

lemma step_eq (s : ℝ≥0) (x : A (Q × K)) {p : A (Q × K)}
    (hp : p ∈ products) (h : raise s p = splitState (raise s x)) :
    gradeStep s x = p := by
  apply dist_eq_zero.mp
  rw [← raise_isometry s (step_product ..) hp, h, raise_step, dist_self]

def loss (s : ℝ≥0) (x : A (Q × K)) : ℝ :=
  dist (raise s x) (splitState (raise s x)) ^ 2

lemma step_sq {s t : ℝ≥0} (h : s ≤ t) (x : A (Q × K)) :
    loss t x + dist (gradeStep t x) (gradeStep s x) ^ 2 ≤ loss s x := by
  rw [← raise_isometry t (step_product ..) (step_product ..), raise_step]
  refine ((projection _).sq_le (raise_products t (step_product ..))).trans ?_
  obtain ⟨u,rfl⟩ := exists_add_of_le h
  rw [raise_add, raise_add, raise_step]
  exact pow_le_pow_left₀ dist_nonneg (raise_contract ..) 2

end

lemma ok_tendsto_grade {A : StateSpace} {Q K : Type} (x : A (Q × K)) :
    Tendsto (fun s => gradeStep s x) atTop (𝓝 (grade x)) := by
  have hc : CauchySeq (fun s => gradeStep s x) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    let m := ⨅ s, loss s x
    obtain ⟨s,hs⟩ := exists_lt_of_ciInf_lt
      (show m < m + ε^2 from lt_add_of_pos_right m (by positivity))
    refine ⟨s, fun t ht => ?_⟩
    have hlo : m ≤ loss t x := by
      refine ciInf_le ⟨0, ?_⟩ t
      rintro _ ⟨_,rfl⟩
      exact sq_nonneg _
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    linarith [step_sq ht x]
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  have e : grade x = p := hp.limUnder_eq
  rwa [e]

section

variable {A : StateSpace} {Q K : Type}

lemma grade_product (x : A (Q × K)) : grade x ∈ products :=
  closed_products.mem_of_tendsto (ok_tendsto_grade x) (Eventually.of_forall fun _ => step_product ..)

lemma grade_fixed (x : A (Q × K)) (hx : x ∈ products) : grade x = x := by
  refine tendsto_nhds_unique (ok_tendsto_grade x) (tendsto_const_nhds.congr' ?_)
  refine Eventually.of_forall fun s => Eq.symm (step_eq s x hx ?_)
  obtain ⟨q,k,h⟩ := raise_products s hx
  rw [h, split_pack]

lemma grade_contract (x y : A (Q × K)) : dist (grade x) (grade y) ≤ dist x y := by
  refine le_of_tendsto ((ok_tendsto_grade x).dist (ok_tendsto_grade y))
    (Eventually.of_forall fun s => ?_)
  rw [← raise_isometry s (step_product ..) (step_product ..), raise_step, raise_step]
  exact (dist_split ..).trans (raise_contract ..)

lemma grade_raise (x : A (Q × K)) (s : ℝ≥0) :
    grade (raise s x) = raise s (grade x) := by
  have ht : Tendsto (fun t => s + t) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_left (by positivity)) tendsto_id
  refine tendsto_nhds_unique (ok_tendsto_grade _) (((raise_continuous s).continuousAt.tendsto.comp
    ((ok_tendsto_grade x).comp ht)).congr' ?_)
  refine Eventually.of_forall fun t => ?_
  change raise s (gradeStep (s+t) x) = _
  symm
  apply step_eq _ _ (raise_products _ (step_product ..))
  rw [← raise_add, raise_step, ← raise_add]

lemma grade_bus (x : A (Q × K)) (r : Ray (A (Q × K))) (h : ∀ t, r t ∈ products) :
    r.bus (grade x) ≤ r.bus x := by
  apply le_of_tendsto_of_tendsto' (r.tendsto_bus _) (r.tendsto_bus _)
  intro t
  apply mul_le_mul_of_nonneg_left _ r.speed_nonneg
  have := grade_contract x (r t)
  rw [grade_fixed _ (h t)] at this
  exact sub_le_sub_right this _

lemma grade_len (x : A (Q × K)) : A.length (grade x) = A.length x := by
  obtain ⟨_,_⟩ := alphabets x
  have h t : A.anchor (Q × K) t ∈ products := by
    rw [anchor_prod]
    exact product ..
  apply le_antisymm
  · rw [length_neg, length_neg]
    exact grade_bus x _ (fun t => h _)
  · rw [length_def, length_def, neg_le_neg_iff]
    exact grade_bus x _ (fun t => h _)

lemma grade_shift (x : A (Q × K)) (s : ℝ) :
    grade (A.shift x s) = A.shift (grade x) s := by
  have h := pow_le_pow_left₀ dist_nonneg (grade_contract x (A.shift x s)) 2
  rw [dist_comm x, dist_shift_sq, dist_self] at h
  symm
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [dist_shift_sq, grade_len, grade_len, length_shift]
  linear_combination h

lemma grade_fst (x : A (Q × K)) : entropy (grade x) Prod.fst = entropy x Prod.fst := by
  obtain ⟨_,_⟩ := alphabets x
  let r := A.readRay (Prod.fst : Q × K → Q)
  apply le_antisymm
  · apply grade_bus
    intro t
    rw [ray_fst]
    exact product ..
  · apply compare (dist x (grade x) ^ 2)
    intro s
    have h := pow_le_pow_left₀ dist_nonneg (grade_contract (raise s x) (grade x)) 2
    rw [grade_raise, grade_fixed _ (grade_product x), dist_comm _ (grade x)] at h
    change dist (grade x) (r.flow s (grade x)) ^ 2 ≤ dist (r.flow s x) (grade x) ^ 2 at h
    rw [r.dist_flow] at h
    change 2 * s * r.bus x ≤ 2 * s * r.bus (grade x) + _
    linear_combination h + r.evi s x (grade x)

variable {R L : Type}

lemma grade_run (x : A (Q × K)) (e : Q ≃ R) (d : K ≃ L) :
    grade (run (prodCongr e d) x) = run (prodCongr e d) (grade x) := by
  refine tendsto_nhds_unique (ok_tendsto_grade _) (((continuous_run _).continuousAt.tendsto.comp
    (ok_tendsto_grade x)).congr' ?_)
  refine Eventually.of_forall fun s => ?_
  change run _ (gradeStep s x) = _
  have natural (y : A (Q × K)) :
      run (prodCongr e d) (raise s y) = raise s (run (prodCongr e d) y) :=
    run_wave s y e (fun _ => rfl)
  symm
  apply step_eq
  · rw [gradeStep, run_prod]
    exact product ..
  · rw [← natural, raise_step, ← natural, split_run]

lemma grade_tensor (x : A (Q × K)) (y : A (R × L)) :
    grade (run (prodProdProdComm ..) (x ⊠ y)) =
      run (prodProdProdComm ..) (grade x ⊠ grade y) := by
  refine tendsto_nhds_unique (ok_tendsto_grade _) (((continuous_run _).continuousAt.tendsto.comp
    (continuous_pack.continuousAt.tendsto.comp
      ((ok_tendsto_grade x).prodMk_nhds (ok_tendsto_grade y)))).congr' ?_)
  refine Eventually.of_forall fun s => ?_
  change run _ (gradeStep s x ⊠ gradeStep s y) = _
  have nat (x : A (Q × K)) (y : A (R × L)) :
      run (prodProdProdComm ..) (raise s x ⊠ raise s y) =
        raise s (run (prodProdProdComm ..) (x ⊠ y)) := by
    rw [raise_wave, raise_wave, ← wave_prod, raise_wave]
    exact run_wave s _ (Equiv.refl _) (fun _ => rfl)
  symm
  apply step_eq
  · rw [cross_products]
    exact ⟨step_product .., step_product ..⟩
  · rw [← nat, raise_step, raise_step, ← nat, split_tensor]

lemma grade_read (x : A (Q × K)) (f : Q → R) (g : K → L) :
    entropy (grade x) (Prod.map f g) ≤ entropy x (Prod.map f g) := by
  obtain ⟨_,_⟩ := alphabets x
  rw [entropy_eq_bus, entropy_eq_bus]
  refine grade_bus x _ (fun t => ?_)
  rw [ray_prod, Ray.pack_apply]
  exact product ..

end

lemma ok_grade_pack {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
    grade (run e x) = gradeQuotient e x ⊠ gradeKernel e x := by
  change _ = splitState (grade (run e x))
  obtain ⟨q,k,h⟩ := grade_product (run e x)
  rw [h, split_pack]

lemma ok_grade_length {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
    A.length (gradeQuotient e x) + A.length (gradeKernel e x) = A.length x := by
  rw [← length_pack, ← ok_grade_pack, grade_len, length_run]

lemma ok_gradeQuotient_length {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
    A.length (gradeQuotient e x) = - entropy x (fun p => (e p).1) := by
  have h := grade_fst (run e x)
  rw [ok_grade_pack, total_left, entropy_run] at h
  rw [← h, neg_neg]

lemma contract_pair {A : StateSpace} {X Q K : Type}
    (e : X ≃ Q × K) (x y : A X) :
    dist (gradeQuotient e x ⊠ gradeKernel e x) (gradeQuotient e y ⊠ gradeKernel e y) ≤ dist x y := by
  rw [← ok_grade_pack, ← ok_grade_pack]
  simpa only [dist_run] using grade_contract (run e x) (run e y)

lemma ok_dist_grade {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
    dist (gradeQuotient e x) (gradeQuotient e y) ^ 2 + dist (gradeKernel e x) (gradeKernel e y) ^ 2 ≤ dist x y ^ 2 := by
  rw [← sq_pack]
  exact pow_le_pow_left₀ dist_nonneg (contract_pair e x y) 2

lemma ok_dist_gradeQuotient {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
    dist (gradeQuotient e x) (gradeQuotient e y) ≤ dist x y :=
  (left_le ..).trans (contract_pair e x y)

lemma ok_dist_gradeKernel {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
    dist (gradeKernel e x) (gradeKernel e y) ≤ dist x y :=
  (right_le ..).trans (contract_pair e x y)

lemma grade_agrees {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (q : A Q) (k : A K)
    (h : grade (run e x) = q ⊠ k) :
    gradeQuotient e x = q ∧ gradeKernel e x = k := by
  rwa [ok_grade_pack, pack_eq] at h

section
variable {A : StateSpace} {X Q K Y R L : Type}

lemma agrees_product (e : X ≃ Q × K) (x : A X) {q : A Q} {k : A K}
    (h : run e x = q ⊠ k) : gradeQuotient e x = q ∧ gradeKernel e x = k := by
  apply grade_agrees
  rw [h]
  exact grade_fixed _ (product ..)

lemma pair_shift (e : X ≃ Q × K) (x : A X) (s : ℝ) :
    gradeQuotient e (A.shift x s) = A.shift (gradeQuotient e x) s ∧
    gradeKernel e (A.shift x s) = A.shift (gradeKernel e x) s := by
  apply grade_agrees
  rw [A.run_shift, grade_shift, ok_grade_pack, shift_pack]

lemma pair_zip (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
    gradeQuotient (zipChart e d) (x ⊠ y) = gradeQuotient e x ⊠ gradeQuotient d y ∧
    gradeKernel (zipChart e d) (x ⊠ y) = gradeKernel e x ⊠ gradeKernel d y := by
  apply grade_agrees
  rw [zipChart, run_trans, run_prod, grade_tensor, ok_grade_pack, ok_grade_pack, shuffle]

lemma pair_run (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
    gradeQuotient d (run f x) = run g (gradeQuotient e x) ∧
    gradeKernel d (run f x) = run h (gradeKernel e x) := by
  apply grade_agrees
  have hs : f.trans d = e.trans (prodCongr g h) := by
    apply Equiv.ext
    intro p
    obtain ⟨⟨q,k⟩,rfl⟩ := e.symm.surjective p
    simp [H]
  rw [← run_trans, hs, run_trans, grade_run, ok_grade_pack, run_prod]

end

lemma ok_gradeQuotient_pack {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (q : A Q) (k : A K) :
    gradeQuotient e (run e.symm (q ⊠ k)) = q :=
  (agrees_product e _ (undo' e (q ⊠ k))).1

lemma ok_gradeQuotient_allQ {A : StateSpace} {X : Type} (x : A X) :
    gradeQuotient (allQ X) x = x := by
  have h : run (allQ X) x = x ⊠ vac := by
    state_circuit
    exact Equiv.ext fun _ => rfl
  exact (agrees_product _ _ h).1

lemma ok_gradeQuotient_shift {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (s : ℝ) :
    gradeQuotient e (A.shift x s) = A.shift (gradeQuotient e x) s :=
  (pair_shift e x s).1

lemma ok_gradeQuotient_zip {A : StateSpace} {X Q K Y R L : Type}
    (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
    gradeQuotient (zipChart e d) (x ⊠ y) = gradeQuotient e x ⊠ gradeQuotient d y :=
  (pair_zip e d x y).1

lemma ok_gradeQuotient_run {A : StateSpace} {X Q K Y R L : Type} (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
    gradeQuotient d (run f x) = run g (gradeQuotient e x) :=
  (pair_run e d f g h H x).1

lemma ok_gradeQuotient_anchor (A : StateSpace) {X Q K : Type} [Alphabet X] [Alphabet Q] (e : X ≃ Q × K) (s : ℝ) :
    gradeQuotient e (A.anchor X s) = A.anchor Q s := by
  have := (alphabets (run e (A.anchor X s))).2
  have h : run e (A.anchor X s) = A.anchor Q s ⊠ A.anchor K s := by
    rw [run_anchor, anchor_prod]
  exact (agrees_product _ _ h).1

lemma ok_gradeKernel_pack {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (q : A Q) (k : A K) :
    gradeKernel e (run e.symm (q ⊠ k)) = k :=
  (agrees_product e _ (undo' e (q ⊠ k))).2

lemma ok_gradeKernel_allK {A : StateSpace} {X : Type} (x : A X) :
    gradeKernel (allK X) x = x := by
  have h : run (allK X) x = vac ⊠ x := by
    state_circuit
    exact Equiv.ext fun _ => rfl
  exact (agrees_product _ _ h).2

lemma ok_gradeKernel_shift {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (s : ℝ) :
    gradeKernel e (A.shift x s) = A.shift (gradeKernel e x) s :=
  (pair_shift e x s).2

lemma ok_gradeKernel_zip {A : StateSpace} {X Q K Y R L : Type}
    (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
    gradeKernel (zipChart e d) (x ⊠ y) = gradeKernel e x ⊠ gradeKernel d y :=
  (pair_zip e d x y).2

lemma ok_gradeKernel_run {A : StateSpace} {X Q K Y R L : Type} (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
    gradeKernel d (run f x) = run h (gradeKernel e x) :=
  (pair_run e d f g h H x).2

lemma ok_gradeKernel_anchor (A : StateSpace) {X Q K : Type} [Alphabet X] [Alphabet K] (e : X ≃ Q × K) (s : ℝ) :
    gradeKernel e (A.anchor X s) = A.anchor K s := by
  have := (alphabets (run e (A.anchor X s))).1
  have h : run e (A.anchor X s) = A.anchor Q s ⊠ A.anchor K s := by
    rw [run_anchor, anchor_prod]
  exact (agrees_product _ _ h).2

lemma ok_entropy_grade {A : StateSpace} {X Q K R L : Type} (e : X ≃ Q × K) (x : A X) (f : Q → R) (g : K → L) :
    entropy (gradeQuotient e x) f + entropy (gradeKernel e x) g ≤
    entropy x (fun p => (f (e p).1, g (e p).2)) := by
  rw [← entropy_pack, ← ok_grade_pack]
  exact (grade_read (run e x) f g).trans_eq (entropy_run ..)

lemma ok_entropy_gradeQuotient {A : StateSpace} {X Q K R : Type} (e : X ≃ Q × K) (x : A X) (f : Q → R) :
    entropy (gradeQuotient e x) f ≤ entropy x (fun p => f (e p).1) := by
  have h := ok_entropy_grade e x f (fun _ => ())
  rw [entropy_const, add_zero] at h
  refine h.trans_eq (entropy_congr _ .fst ?_)
  exact fun _ _ hp => Prod.ext hp rfl

lemma ok_entropy_gradeKernel {A : StateSpace} {X Q K R : Type} (e : X ≃ Q × K) (x : A X) (f : K → R) :
    entropy (gradeKernel e x) f ≤ entropy x (fun p => f (e p).2) := by
  have h := ok_entropy_grade e x (fun _ => ()) f
  rw [entropy_const, zero_add] at h
  refine h.trans_eq (entropy_congr _ .snd ?_)
  exact fun _ _ hp => Prod.ext rfl hp

theorem proveGradeLaw : GradeLaw where
  tendsto_grade := @ok_tendsto_grade
  grade_pack := @ok_grade_pack
  grade_length := @ok_grade_length
  gradeQuotient_length := @ok_gradeQuotient_length
  dist_grade := @ok_dist_grade
  gradeQuotient_allQ := @ok_gradeQuotient_allQ
  gradeKernel_allK := @ok_gradeKernel_allK
  dist_gradeQuotient := @ok_dist_gradeQuotient
  gradeQuotient_shift := @ok_gradeQuotient_shift
  gradeQuotient_pack := @ok_gradeQuotient_pack
  gradeQuotient_anchor := @ok_gradeQuotient_anchor
  gradeQuotient_zip := @ok_gradeQuotient_zip
  dist_gradeKernel := @ok_dist_gradeKernel
  gradeKernel_shift := @ok_gradeKernel_shift
  gradeKernel_pack := @ok_gradeKernel_pack
  gradeKernel_anchor := @ok_gradeKernel_anchor
  gradeKernel_zip := @ok_gradeKernel_zip
  gradeQuotient_run := @ok_gradeQuotient_run
  gradeKernel_run := @ok_gradeKernel_run
  raise_pack := @ok_raise_pack
  entropy_grade := @ok_entropy_grade
  entropy_gradeQuotient := @ok_entropy_gradeQuotient
  entropy_gradeKernel := @ok_entropy_gradeKernel

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
