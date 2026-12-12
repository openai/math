module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Flag

/-!
# Quantitative splitting after raising
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Proof

variable [Digit]

open OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv Hush

attribute [local instance] proveReading proveDefectLaw proveControlLaw proveSplitLaw proveGradeLaw

/-- Grading a keyed product state with an anchor.
The key becomes perfectly usable after flowing the first register. -/
lemma grade_key {A : Arena} {Q K : Type} [Alphabet K] {l : ℝ} {q : A Q}
    (hq : Lower l q) (g : Q → Perm K) (t : ℝ)
    (free : ∀ z : A Q, Lower t z → Free (z ⊠ A.anchor K t) (byKey g)) :
    grade (run (byKey g) (q ⊠ A.anchor K t)) = q ⊠ A.anchor K t := by
  let s := (t-l).toNNReal
  have hot : Lower t (A.shift q s) := by
    apply Lower.mono (hq.shift s)
    have : t-l ≤ s := by simp [s]
    linarith
  refine (grade_eq_of_raise _ (q ⊠ A.anchor K t) s ?_).trans (grade_fixed _ ?_)
  · rw [raise_wave, ← run_wave _ _ (f := Prod.fst) (Equiv.refl Q) (fun _ => rfl),
      ← raise_wave, raise_pack]
    exact free _ hot
  · exact ⟨_,_,rfl⟩

lemma ok_dist_recap {A : Arena} {X Y : Type} [AddCommGroup Y] [Alphabet Y]
    (e : X ≃ Y) {l : ℝ} {x : A X} (hx : Lower l x) (t : ℝ) :
    dist (gradeQ (mixQuot e) (x ⊠ A.anchor Y t)) (run e x) ≤
    displacement id (A.anchor Y t) (run e x) := by
  have := A.alphabet x
  let b := A.anchor Y t ⊠ run e x
  let swap := (prodComm Y Y).trans (e.symm.prodCongr (Equiv.refl Y))
  have actual : run swap b = x ⊠ A.anchor Y t := by
    unfold b
    state_circuit
    apply Equiv.ext; rintro ⟨_,_⟩; simp [swap]
  let z := run swap (run (shear id) b)
  let g (q : Y) := e.trans ((Equiv.subLeft q).trans e.symm)
  have ideal : run (mixQuot e) z = run (byKey g) (run e x ⊠ A.anchor X t) := by
    rw [← A.run_anchor e.symm]
    unfold z b
    state_circuit
    apply Equiv.ext; rintro ⟨_,_⟩; simp [swap,g]
  have agree : gradeQ (mixQuot e) z = run e x := by
    refine (grade_agrees _ _ _ _ ((congrArg grade ideal).trans (grade_key (hx.run e) g t ?_))).1
    intro v hot
    have neg : Free (v ⊠ A.anchor Y t) (prodCongr (.refl Y) (Equiv.neg Y)) :=
      Free.pack (run_id v) (A.run_anchor _ _)
    apply ((free (hot id)).trans neg).via (e := prodCongr (.refl _) e)
    · rw [run_prod, run_anchor]
      exact congrArg (· ⊠ A.anchor Y t) (run_id v)
    · simp [g]
  conv_lhs => arg 2; rw [← agree]
  refine (dist_gradeQ _ _ _).trans_eq ?_
  rw [dist_comm, ← actual]
  exact dist_run swap (run (shear id) b) b

lemma ok_dist_gradeQ_mix {A : Arena} {X : Type} [AddCommGroup X] [Alphabet X]
    {l : ℝ} {x : A X} (hx : Lower l x) (t : ℝ) :
    dist (gradeQ (mixQuot id) (x ⊠ A.anchor X t)) x ≤ displacement id (A.anchor X t) x := by
  have h := ok_dist_recap (Equiv.refl X) hx t
  rw [show run (Equiv.refl X) x = x from run_id x] at h
  exact h

/-! ## Pure kernel shear -/

section

variable {A : Arena} {X Q K : Type}
  [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K] {e : X ≃ Q × K}

lemma pure_cost (he : GoodChart e) {l u : ℝ} {x : A X} (hx : Caps l u x)
    (s : ℝ≥0) (hs : u-l ≤ s) :
    let π p := (e p).1
    let y := wave π s x
    toll (y ⊠ y) (shear (fun p => he.incl (e p).2)) ≤ displacement id x x := by
  intro π y
  have := A.alphabet x
  let f (q : Q) := e.symm (q,0)
  let g := shear (f ∘ π)
  have key : Free (y ⊠ x) g := by
    apply relay (A.anchor X (l+s))
    · exact send_wave hx.lower π s f
    · exact Upper.mono hx.upper (by linarith : u ≤ l + s) id
  let k := shear (fun p => he.incl (e p).2)
  have k_eq : k = g.symm.trans (shear id) := by
    apply Equiv.ext
    rintro ⟨p,r⟩
    obtain ⟨⟨q,t⟩,rfl⟩ := e.symm.surjective p
    simp [k,g,π,f,he.incl_apply]
    rw [he.split q t]
    abel
  calc
    toll (y ⊠ y) k ≤ toll (y ⊠ x) k := by
      rw [show y ⊠ y = wave (fun p => π p.2) s (y ⊠ x) from (wave_right π s x y).symm]
      apply toll_wave _ _ _ _ (Equiv.refl Q)
      intro p
      simp [π,k, ← he.proj_apply, he.incl_apply]
    _ = toll (y ⊠ x) (shear id) := by rw [k_eq, toll, run_trans, key.inv.eq]; rfl
    _ ≤ toll (x ⊠ x) (shear id) := by
      unfold y
      rw [← wave_left]
      exact toll_wave _ _ _ _ (Equiv.refl Q) (fun _ => rfl)

end

section

variable {A : Arena} {Q K : Type} [AddCommGroup K]

def wash (Q K : Type) [AddCommGroup K] : Perm ((Q × K) × (Q × K)) :=
  byKey (fun p => (Equiv.refl Q).prodCongr (Equiv.subRight p.2))

lemma weave_wash (x y : A (Q × K)) :
    run (weave (wash Q K)) (x ⊠ y) =
     run ((Equiv.refl (Q × K)).prodCongr (prodComm K Q))
      (run (prodProdProdComm ..)
        (run ((Equiv.refl Q).prodCongr (Equiv.neg K)) x ⊠ run (prodComm Q K) y)) := by
  state_circuit
  apply Equiv.ext
  rintro ⟨⟨_,_⟩,_,_⟩
  simp [weave, wash]

lemma weave_splits (x y : A (Q × K)) :
    ∃ p ∈ products, ∃ v : A (Q × K),
      splitState (run (weave (wash Q K)) (x ⊠ y)) = p ⊠ v := by
  rw [weave_wash, split_run, split_tensor]
  unfold splitState
  rw [shuffle, run_prod]
  exact ⟨_, ⟨_,_, run_id _⟩, _, rfl⟩

lemma wash_bound (x : A (Q × K)) :
    dist x (grade x) ≤ 6 * toll (x ⊠ x) (wash Q K) := by
  let d := toll (x ⊠ x) (wash Q K)
  obtain ⟨p,hp,v,h⟩ := weave_splits x x
  have hxp : dist x p ≤ 3*d := calc
    _ ≤ dist (x ⊠ x) (p ⊠ v) := by
      refine le_of_sq_le_sq ?_ dist_nonneg
      rw [sq_pack]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ toll (x ⊠ x) (weave (wash Q K)) := by
      have hs := dist_split (run (weave (wash Q K)) (x ⊠ x)) (x ⊠ x)
      rw [h, split_pack, dist_comm] at hs
      exact hs
    _ ≤ 2*d + d := toll_weave _ _ _
    _ = _ := by ring
  have c := grade_contract x p
  rw [grade_fixed p hp] at c
  change _ ≤ 6*d
  linarith [dist_triangle_right x (grade x) p]

end

lemma ok_separation {A : Arena} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {l u : ℝ} {e : X ≃ Q × K} (he : GoodChart e)
    {x : A X} (hx : Caps l u x) {s : ℝ≥0} (hs : u-l ≤ s) :
    dist (raise s (run e x)) (A.shift (gradeQ e x) s ⊠ gradeK e x) ≤ 6 * displacement id x x := by
  rw [← raise_pack, ← grade_pack, ← grade_raise]
  refine (wash_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let y := wave (fun p => (e p).1) s x
  have eq : raise s (run e x) = run e y :=
    (run_wave s x (g := Prod.fst) (e := e) (f := fun p => (e p).1) (Equiv.refl Q) (fun _ => rfl)).symm
  rw [eq]
  refine Eq.trans_le ?_ (pure_cost he hx s hs)
  symm
  apply toll_via (run_prod e e y y)
  rintro ⟨p,r⟩
  obtain ⟨⟨q,k⟩,rfl⟩ := e.symm.surjective r
  simp [wash, sub_eq_add_neg]
  rw [← map_neg, he.incl_apply, he.add_symm, e.apply_symm_apply]

theorem proveFlagLaw : FlagLaw where
  defect_grade := @ok_defect_grade _
  displacement_grade := @ok_displacement_grade _
  Lower_gradeQ := @ok_Lower_gradeQ _
  Lower_gradeK := @ok_Lower_gradeK _
  upper_gradeQ_mix := @ok_upper_gradeQ_mix _
  Caps_gradeQ := @ok_Caps_gradeQ _
  gradeQ_section := @ok_gradeQ_section _
  Caps_gradeK := @ok_Caps_gradeK _
  gradeK_section := @ok_gradeK_section _
  length_lowOut := @ok_length_lowOut _
  length_highOut := @ok_length_highOut _
  Caps_lowOut := @ok_Caps_lowOut _
  Caps_highOut := @ok_Caps_highOut _
  dist_gradeQ_mix := @ok_dist_gradeQ_mix _
  separation := @ok_separation _
  defect_gradeQ_out := @ok_defect_gradeQ_out _
  defect_gradeK_in := @ok_defect_gradeK_in _
  defect_gradeQ_in := @ok_defect_gradeQ_in _
  defect_gradeK_out := @ok_defect_gradeK_out _
  dist_recap := @ok_dist_recap _

omit [Digit] in
/-- Wire calculus on any Arena. -/
theorem calculusFacts : Facts where
  laws := by
    intro
    exact @Laws.mk _ proveReading proveDefectLaw proveControlLaw proveSplitLaw proveGradeLaw proveFlagLaw

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Proof
