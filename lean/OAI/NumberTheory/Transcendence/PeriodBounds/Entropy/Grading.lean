module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Split
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Raise


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Proof

variable [Digit]

open OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv Hush
open Split hiding projection

attribute [local instance] proveReading proveSplitLaw

lemma ok_raise_pack {A : Arena} {Q K : Type} (q : A Q) (k : A K) (s : ℝ≥0) :
    raise s (q ⊠ k) = A.shift q s ⊠ k :=
  wave_fst s q k

section

variable {A : Arena} {Q K : Type}

lemma raise_wave (s : ℝ≥0) (x : A (Q × K)) : raise s x = wave Prod.fst s x := rfl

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

lemma ok_tendsto_grade {A : Arena} {Q K : Type} (x : A (Q × K)) :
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

variable {A : Arena} {Q K : Type}

lemma grade_product (x : A (Q × K)) : grade x ∈ products :=
  closed_products.mem_of_tendsto (ok_tendsto_grade x) (Eventually.of_forall fun _ => step_product ..)

lemma crotchet_fixed (s : ℝ≥0) (x : A (Q × K)) (hx : x ∈ products) : gradeStep s x = x := by
  apply step_eq s x hx
  obtain ⟨q,k,h⟩ := raise_products s hx
  rw [h, split_pack]

lemma crotchet_contract (s : ℝ≥0) (x y : A (Q × K)) : dist (gradeStep s x) (gradeStep s y) ≤ dist x y := by
  rw [← raise_isometry s (step_product ..) (step_product ..), raise_step, raise_step]
  exact (dist_split ..).trans (raise_contract ..)

lemma crotchet_bus (s : ℝ≥0) (x : A (Q × K)) (r : Ray (A (Q × K))) (h : ∀ t, r t ∈ products) :
    r.bus (gradeStep s x) ≤ r.bus x := by
  apply le_of_tendsto_of_tendsto' (r.tendsto_bus _) (r.tendsto_bus _)
  intro t
  apply mul_le_mul_of_nonneg_left _ r.speed_nonneg
  have := crotchet_contract s x (r t)
  rw [crotchet_fixed s _ (h t)] at this
  exact sub_le_sub_right this _

lemma crotchet_len (s : ℝ≥0) (x : A (Q × K)) : A.length (gradeStep s x) = A.length x := by
  obtain ⟨_,_⟩ := alphabets x
  have h t : A.anchor (Q × K) t ∈ products := by
    rw [anchor_prod]
    exact product ..
  apply le_antisymm
  · rw [length_neg, length_neg]
    exact crotchet_bus s x _ (fun t => h _)
  · rw [length_def, length_def, neg_le_neg_iff]
    exact crotchet_bus s x _ (fun t => h _)

lemma crotchet_shift (s : ℝ≥0) (x : A (Q × K)) (t : ℝ) :
    gradeStep s (A.shift x t) = A.shift (gradeStep s x) t := by
  have h := pow_le_pow_left₀ dist_nonneg (crotchet_contract s x (A.shift x t)) 2
  rw [dist_comm x, dist_shift_sq, dist_self] at h
  symm
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [dist_shift_sq, crotchet_len, crotchet_len, length_shift]
  linear_combination h

lemma grade_fixed (x : A (Q × K)) (hx : x ∈ products) : grade x = x := by
  refine tendsto_nhds_unique (ok_tendsto_grade x) (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun s => (crotchet_fixed s x hx).symm

lemma grade_contract (x y : A (Q × K)) : dist (grade x) (grade y) ≤ dist x y := by
  refine le_of_tendsto ((ok_tendsto_grade x).dist (ok_tendsto_grade y))
    (Eventually.of_forall fun s => crotchet_contract s x y)

lemma grade_bus (x : A (Q × K)) (r : Ray (A (Q × K))) (h : ∀ t, r t ∈ products) :
    r.bus (grade x) ≤ r.bus x := by
  refine le_of_tendsto (r.continuous_bus.continuousAt.tendsto.comp (ok_tendsto_grade x))
    (Eventually.of_forall fun s => crotchet_bus s x r h)

lemma grade_len (x : A (Q × K)) : A.length (grade x) = A.length x := by
  exact tendsto_nhds_unique (A.continuous_length.continuousAt.tendsto.comp (ok_tendsto_grade x))
    (tendsto_const_nhds.congr fun s => (crotchet_len s x).symm)

lemma grade_shift (x : A (Q × K)) (s : ℝ) :
    grade (A.shift x s) = A.shift (grade x) s := by
  exact tendsto_nhds_unique (ok_tendsto_grade _) (((A.isometry_shift s).continuous.continuousAt.tendsto.comp
    (ok_tendsto_grade x)).congr fun t => (crotchet_shift t x s).symm)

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
    rw [grade_raise_of ok_raise_pack ok_tendsto_grade, grade_fixed _ (grade_product x), dist_comm _ (grade x)] at h
    change dist (grade x) (r.flow s (grade x)) ^ 2 ≤ dist (r.flow s x) (grade x) ^ 2 at h
    rw [r.dist_flow] at h
    change 2 * s * r.bus x ≤ 2 * s * r.bus (grade x) + _
    linear_combination h + r.evi s x (grade x)

variable {R L : Type}

lemma crotchet_run (s : ℝ≥0) (x : A (Q × K)) (e : Q ≃ R) (d : K ≃ L) :
    gradeStep s (run (prodCongr e d) x) = run (prodCongr e d) (gradeStep s x) := by
  have natural (y : A (Q × K)) :
      run (prodCongr e d) (raise s y) = raise s (run (prodCongr e d) y) :=
    run_wave s y e (fun _ => rfl)
  apply step_eq
  · rw [gradeStep, run_prod]
    exact product ..
  · rw [← natural, raise_step, ← natural, split_run]

lemma grade_run (x : A (Q × K)) (e : Q ≃ R) (d : K ≃ L) :
    grade (run (prodCongr e d) x) = run (prodCongr e d) (grade x) := by
  refine tendsto_nhds_unique (ok_tendsto_grade _) (((continuous_run _).continuousAt.tendsto.comp
    (ok_tendsto_grade x)).congr' ?_)
  exact Eventually.of_forall fun s => (crotchet_run s x e d).symm

lemma crotchet_tensor (s : ℝ≥0) (x : A (Q × K)) (y : A (R × L)) :
    gradeStep s (run (prodProdProdComm ..) (x ⊠ y)) =
      run (prodProdProdComm ..) (gradeStep s x ⊠ gradeStep s y) := by
  have nat (x : A (Q × K)) (y : A (R × L)) :
      run (prodProdProdComm ..) (raise s x ⊠ raise s y) =
        raise s (run (prodProdProdComm ..) (x ⊠ y)) := by
    rw [raise_wave, raise_wave, ← wave_prod, raise_wave]
    exact run_wave s _ (Equiv.refl _) (fun _ => rfl)
  apply step_eq
  · rw [gradeStep, gradeStep, shuffle]
    exact product ..
  · rw [← nat, raise_step, raise_step, ← nat, split_tensor]

lemma grade_tensor (x : A (Q × K)) (y : A (R × L)) :
    grade (run (prodProdProdComm ..) (x ⊠ y)) =
      run (prodProdProdComm ..) (grade x ⊠ grade y) := by
  refine tendsto_nhds_unique (ok_tendsto_grade _) (((continuous_run _).continuousAt.tendsto.comp
    (continuous_pack.continuousAt.tendsto.comp
      ((ok_tendsto_grade x).prodMk_nhds (ok_tendsto_grade y)))).congr' ?_)
  exact Eventually.of_forall fun s => (crotchet_tensor s x y).symm

lemma grade_read (x : A (Q × K)) (f : Q → R) (g : K → L) :
    entropy (grade x) (Prod.map f g) ≤ entropy x (Prod.map f g) := by
  obtain ⟨_,_⟩ := alphabets x
  rw [entropy_eq_bus, entropy_eq_bus]
  refine grade_bus x _ (fun t => ?_)
  rw [ray_prod, Ray.pack_apply]
  exact product ..

end

lemma ok_grade_pack {A : Arena} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
    grade (run e x) = gradeQ e x ⊠ gradeK e x := by
  change _ = splitState (grade (run e x))
  obtain ⟨q,k,h⟩ := grade_product (run e x)
  rw [h, split_pack]

lemma ok_grade_length {A : Arena} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
    A.length (gradeQ e x) + A.length (gradeK e x) = A.length x := by
  rw [← length_pack, ← ok_grade_pack, grade_len, length_run]

lemma ok_gradeQ_length {A : Arena} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
    A.length (gradeQ e x) = - entropy x (fun p => (e p).1) := by
  have h := grade_fst (run e x)
  rw [ok_grade_pack, total_left, entropy_run] at h
  rw [← h, neg_neg]

lemma contract_pair {A : Arena} {X Q K : Type}
    (e : X ≃ Q × K) (x y : A X) :
    dist (gradeQ e x ⊠ gradeK e x) (gradeQ e y ⊠ gradeK e y) ≤ dist x y := by
  rw [← ok_grade_pack, ← ok_grade_pack]
  simpa only [dist_run] using grade_contract (run e x) (run e y)

lemma ok_dist_grade {A : Arena} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
    dist (gradeQ e x) (gradeQ e y) ^ 2 + dist (gradeK e x) (gradeK e y) ^ 2 ≤ dist x y ^ 2 := by
  rw [← sq_pack]
  exact pow_le_pow_left₀ dist_nonneg (contract_pair e x y) 2

lemma ok_dist_gradeQ {A : Arena} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
    dist (gradeQ e x) (gradeQ e y) ≤ dist x y :=
  (left_le ..).trans (contract_pair e x y)

lemma ok_dist_gradeK {A : Arena} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
    dist (gradeK e x) (gradeK e y) ≤ dist x y :=
  (right_le ..).trans (contract_pair e x y)

lemma grade_agrees {A : Arena} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (q : A Q) (k : A K)
    (h : grade (run e x) = q ⊠ k) :
    gradeQ e x = q ∧ gradeK e x = k := by
  rwa [ok_grade_pack, pack_eq] at h

section
variable {A : Arena} {X Q K Y R L : Type}

lemma agrees_product (e : X ≃ Q × K) (x : A X) {q : A Q} {k : A K}
    (h : run e x = q ⊠ k) : gradeQ e x = q ∧ gradeK e x = k := by
  apply grade_agrees
  rw [h]
  exact grade_fixed _ (product ..)

lemma pair_shift (e : X ≃ Q × K) (x : A X) (s : ℝ) :
    gradeQ e (A.shift x s) = A.shift (gradeQ e x) s ∧
    gradeK e (A.shift x s) = A.shift (gradeK e x) s := by
  apply grade_agrees
  rw [A.run_shift, grade_shift, ok_grade_pack, shift_pack]

lemma pair_zip (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
    gradeQ (zipChart e d) (x ⊠ y) = gradeQ e x ⊠ gradeQ d y ∧
    gradeK (zipChart e d) (x ⊠ y) = gradeK e x ⊠ gradeK d y := by
  apply grade_agrees
  rw [zipChart, run_trans, run_prod, grade_tensor, ok_grade_pack, ok_grade_pack, shuffle]

lemma pair_run (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
    gradeQ d (run f x) = run g (gradeQ e x) ∧
    gradeK d (run f x) = run h (gradeK e x) := by
  apply grade_agrees
  have hs : f.trans d = e.trans (prodCongr g h) := by
    apply Equiv.ext
    intro p
    obtain ⟨⟨q,k⟩,rfl⟩ := e.symm.surjective p
    simp [H]
  rw [← run_trans, hs, run_trans, grade_run, ok_grade_pack, run_prod]

end

lemma ok_gradeQ_pack {A : Arena} {X Q K : Type} (e : X ≃ Q × K) (q : A Q) (k : A K) :
    gradeQ e (run e.symm (q ⊠ k)) = q :=
  (agrees_product e _ (undo' e (q ⊠ k))).1

lemma ok_gradeQ_allQ {A : Arena} {X : Type} (x : A X) :
    gradeQ (allQ X) x = x := by
  have h : run (allQ X) x = x ⊠ vac := by
    state_circuit
    exact Equiv.ext fun _ => rfl
  exact (agrees_product _ _ h).1

lemma ok_gradeQ_shift {A : Arena} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (s : ℝ) :
    gradeQ e (A.shift x s) = A.shift (gradeQ e x) s :=
  (pair_shift e x s).1

lemma ok_gradeQ_zip {A : Arena} {X Q K Y R L : Type}
    (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
    gradeQ (zipChart e d) (x ⊠ y) = gradeQ e x ⊠ gradeQ d y :=
  (pair_zip e d x y).1

lemma ok_gradeQ_run {A : Arena} {X Q K Y R L : Type} (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
    gradeQ d (run f x) = run g (gradeQ e x) :=
  (pair_run e d f g h H x).1

lemma ok_gradeQ_anchor (A : Arena) {X Q K : Type} [Alphabet X] [Alphabet Q] (e : X ≃ Q × K) (s : ℝ) :
    gradeQ e (A.anchor X s) = A.anchor Q s := by
  have := (alphabets (run e (A.anchor X s))).2
  have h : run e (A.anchor X s) = A.anchor Q s ⊠ A.anchor K s := by
    rw [run_anchor, anchor_prod]
  exact (agrees_product _ _ h).1

lemma ok_gradeK_pack {A : Arena} {X Q K : Type} (e : X ≃ Q × K) (q : A Q) (k : A K) :
    gradeK e (run e.symm (q ⊠ k)) = k :=
  (agrees_product e _ (undo' e (q ⊠ k))).2

lemma ok_gradeK_allK {A : Arena} {X : Type} (x : A X) :
    gradeK (allK X) x = x := by
  have h : run (allK X) x = vac ⊠ x := by
    state_circuit
    exact Equiv.ext fun _ => rfl
  exact (agrees_product _ _ h).2

lemma ok_gradeK_shift {A : Arena} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (s : ℝ) :
    gradeK e (A.shift x s) = A.shift (gradeK e x) s :=
  (pair_shift e x s).2

lemma ok_gradeK_zip {A : Arena} {X Q K Y R L : Type}
    (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
    gradeK (zipChart e d) (x ⊠ y) = gradeK e x ⊠ gradeK d y :=
  (pair_zip e d x y).2

lemma ok_gradeK_run {A : Arena} {X Q K Y R L : Type} (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
    gradeK d (run f x) = run h (gradeK e x) :=
  (pair_run e d f g h H x).2

lemma ok_gradeK_anchor (A : Arena) {X Q K : Type} [Alphabet X] [Alphabet K] (e : X ≃ Q × K) (s : ℝ) :
    gradeK e (A.anchor X s) = A.anchor K s := by
  have := (alphabets (run e (A.anchor X s))).1
  have h : run e (A.anchor X s) = A.anchor Q s ⊠ A.anchor K s := by
    rw [run_anchor, anchor_prod]
  exact (agrees_product _ _ h).2

lemma ok_entropy_grade {A : Arena} {X Q K R L : Type} (e : X ≃ Q × K) (x : A X) (f : Q → R) (g : K → L) :
    entropy (gradeQ e x) f + entropy (gradeK e x) g ≤
    entropy x (fun p => (f (e p).1, g (e p).2)) := by
  rw [← entropy_pack, ← ok_grade_pack]
  exact (grade_read (run e x) f g).trans_eq (entropy_run ..)

lemma ok_entropy_gradeQ {A : Arena} {X Q K R : Type} (e : X ≃ Q × K) (x : A X) (f : Q → R) :
    entropy (gradeQ e x) f ≤ entropy x (fun p => f (e p).1) := by
  have h := ok_entropy_grade e x f (fun _ => ())
  rw [entropy_const, add_zero] at h
  refine h.trans_eq (entropy_congr _ .fst ?_)
  exact fun _ _ hp => Prod.ext hp rfl

lemma ok_entropy_gradeK {A : Arena} {X Q K R : Type} (e : X ≃ Q × K) (x : A X) (f : K → R) :
    entropy (gradeK e x) f ≤ entropy x (fun p => f (e p).2) := by
  have h := ok_entropy_grade e x (fun _ => ()) f
  rw [entropy_const, zero_add] at h
  refine h.trans_eq (entropy_congr _ .snd ?_)
  exact fun _ _ hp => Prod.ext rfl hp

theorem proveGradeLaw : GradeLaw where
  tendsto_grade := @ok_tendsto_grade _
  grade_pack := @ok_grade_pack _
  grade_length := @ok_grade_length _
  gradeQ_length := @ok_gradeQ_length _
  dist_grade := @ok_dist_grade _
  gradeQ_allQ := @ok_gradeQ_allQ _
  gradeK_allK := @ok_gradeK_allK _
  dist_gradeQ := @ok_dist_gradeQ _
  gradeQ_shift := @ok_gradeQ_shift _
  gradeQ_pack := @ok_gradeQ_pack _
  gradeQ_anchor := @ok_gradeQ_anchor _
  gradeQ_zip := @ok_gradeQ_zip _
  dist_gradeK := @ok_dist_gradeK _
  gradeK_shift := @ok_gradeK_shift _
  gradeK_pack := @ok_gradeK_pack _
  gradeK_anchor := @ok_gradeK_anchor _
  gradeK_zip := @ok_gradeK_zip _
  gradeQ_run := @ok_gradeQ_run _
  gradeK_run := @ok_gradeK_run _
  raise_pack := @ok_raise_pack _
  entropy_grade := @ok_entropy_grade _
  entropy_gradeQ := @ok_entropy_gradeQ _
  entropy_gradeK := @ok_entropy_gradeK _

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Proof
