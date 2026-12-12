module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NNormal
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NQuiver

/-! # Fixed classes have the normal form -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back.Dense

open Betti Function

open Groups LinTensorQuiver

variable {X Y : SP} {g : Ops M} {i j k a b t : ℤ}

lemma insert_pw (f : Y.alg ⟶ X.alg) (L : X.H ℚ 2) (n : ℕ)
    (d : n*2+i = a) (h : i+j = k) (h' : a+j = t)
    (x : X.H ℂ i) (y : Y.H ℂ j) :
    cupH h' (pb f (pw (cx L) n d x)) y =
      pw (cx (pb f L)) n (by omega) (cupH h (pb f x) y) := by
  have eq : pb f (pw (cx L) n d x) = pw (cx (pb f L)) n d (pb f x) := by
    rw [cx_pb]
    exact (cupOp_pull _).powMul _ _ _ _
  rw [eq,pw_cup _ _ _ d]

variable [Kit]

lemma orthog (hg : Q.IsOp g) (f : Y.alg ⟶ X.alg) (h : i+j = k) (h' : a+b = t)
    (d : k+t = 2*Y.dim) (hi : 2*X.dim < i+a)
    (x : X.H ℂ i) (y : Y.H ℂ j) (x' : X.H ℂ a) (y' : Y.H ℂ b) :
    cupH d (act g Y k (cupH h (pb f x) y)) (cupH h' (pb f x') y') = 0 := by
  obtain ⟨L,p⟩ := pol_exists (emb_exists X).some
  have q := (Hyper.of_polarity p).pull f
  induction x using (pol_hl p).cx'.ind with
  | zero => simp
  | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b, add_zero]
  | str n r hr e u hu =>
    induction x' using (pol_hl p).cx'.ind with
    | zero => simp
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b, add_zero]
    | str m s hs e' v hv =>
      by_cases hc : m < r+s
      · rw [insert_pw _ _ _ e rfl h, act_pw hg q, pw_assoc _ _ _ rfl,
          ← insert_pw _ _ _ rfl h' (by omega),
          pw_pw, pw_vanish hv _ hc]
        simp
      · have hc' : n < s+r := by omega
        rw [insert_pw _ _ _ e' rfl h',
          ← pw_assoc _ _ rfl _ (by omega), ← act_pw hg q,
          ← insert_pw _ _ _ rfl h (by omega),
          pw_pw, pw_vanish hu _ hc']
        simp

lemma orthog_box (hg : Q.IsOp g) (h : i+j = k) (h' : a+b = t)
    (d : k+t = 2*(X.prod Y).dim) (hi : i+a ≠ 2*X.dim)
    (x : X.H ℂ i) (y : Y.H ℂ j) (x' : X.H ℂ a) (y' : Y.H ℂ b) :
    cupH d (act g _ k (box h x y)) (box h' x' y') = 0 := by
  rw [box_eq,box_eq]
  rcases lt_or_gt_of_ne hi with hi | hi
  · have hj : 2*Y.dim < j+b := by rw [dim_prod] at d; omega
    rw [cupH_comm h,cupH_comm h',map_zsmul, map_zsmul,
      map_zsmul (cupH _), LinearMap.smul_apply, orthog hg _ _ _ d hj, smul_zero, smul_zero]
  · exact orthog hg _ _ _ d hi _ _ _ _

open scoped TensorProduct

lemma box_component (h : i+j = k) (d : k+t = 2*(X.prod Y).dim)
    (z : (X.prod Y).H ℂ k) :
    ∃ v ∈ LinearMap.range (TensorProduct.lift (box h)),
      ∀ (a b : ℤ) (e : a+b=t) (x : X.H ℂ a) (y : Y.H ℂ b),
        cupH d v (box e x y) =
          if i+a = 2*X.dim then cupH d z (box e x y) else 0 := by
  induction z using box_ind with
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ _ _ _ => by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨v,hv,p⟩ := ih
    obtain ⟨v',hv',p'⟩ := ih'
    refine ⟨v+v',Submodule.add_mem _ hv hv',fun a b e x y => ?_⟩
    simp only [map_add, LinearMap.add_apply, p, p']
    split <;> simp
  | box i' j' h' x y =>
    by_cases e : i=i'
    · subst i'
      obtain rfl : j=j' := by omega
      refine ⟨box h x y, ⟨x ⊗ₜ[ℂ] y, TensorProduct.lift.tmul ..⟩,fun a b p u v => ?_⟩
      split
      · rfl
      · exact off_box (fun U => highC U) _ _ _ ‹_› _ _ _ _
    · refine ⟨0,Submodule.zero_mem _,fun a b p u v => ?_⟩
      rw [map_zero,LinearMap.zero_apply]
      split
      · rw [off_box (fun U => highC U) _ _ _ (by omega)]
      · rfl

lemma stable (hg : Q.IsOp g) (h : i+j = k) (x : X.H ℂ i) (y : Y.H ℂ j) :
    act g _ k (box h x y) ∈ LinearMap.range (TensorProduct.lift (box h)) := by
  have d : k+(2*(X.prod Y).dim - k) = 2*(X.prod Y).dim := by omega
  obtain ⟨v,hv,p⟩ := box_component h d (act g _ k (box h x y))
  suffices v = act g _ k (box h x y) by rwa [← this]
  refine sub_eq_zero.mp (pdC d (fun z => ?_))
  induction z using box_ind with
  | zero => rw [map_zero]
  | add _ _ a b => rw [map_add,a,b,add_zero]
  | box a b e u w =>
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero,p]
    split
    · rfl
    · exact (orthog_box hg _ _ d ‹_› _ _ _ _).symm

lemma good : Q.Good where
  unit_dim := by
    have := Kit.path base
    exact (constEquiv base.pt ℂ ℂ).finrank_eq.symm.trans (Module.finrank_self _)
  unit _ _ := unit_cross _ _
  injective _ _ := box_injective _
  stable _ _ _ hg := stable hg _
  natural := natural
  symm _ _ := symm_cross _ _
  assoc _ _ _ := assoc_cross _ _
  countable := countable_cover
  nondegenerate _ hg _ := tensor_bijective hg _ _

def projC (X : SP) (i : ℤ) : X.H ℂ i →ₗ[ℂ] X.H ℂ i :=
  (bc _ _).lift (cx ∘ₗ project X i)

lemma projC_cx (x : X.H ℚ i) : projC X i (cx x) = cx (project X i x) :=
  IsBaseChange.lift_eq ..

def projOp : Ops M := fun v => projC v.1 v.2

variable [AlgKit]

lemma proj_op : Q.IsOp projOp := by
  intro v w a ha
  cases ha with
  | @pull X Y i f =>
    intro x
    change projC X i (pb f x) = pb f (projC Y i x)
    induction x using (bc Y i).inductionOn with
    | add _ _ a b => simp only [map_add,a,b]
    | smul _ _ a => simp only [map_smul,a]
    | tmul x => rw [← cx_pb,projC_cx,projC_cx,project_pb,cx_pb]
  | @cup X L h i j d =>
    intro x
    change projC X j (cupH d (cx L) x) = cupH d (cx L) (projC X i x)
    induction x using (bc X i).inductionOn with
    | add _ _ a b => simp only [map_add,a,b]
    | smul _ _ a => simp only [map_smul,a]
    | tmul x => rw [← cx_cup,projC_cx,projC_cx,project_cup h,cx_cup]

variable [TensorQuiver.LocalSpan.{1}]

lemma density (X : SP) (i : ℤ) : Fix X i ≤ N X i := by
  intro x hx
  have : ∀ v : V, FiniteDimensional ℂ (M v) := fun _ => finiteC _ _
  have eq : projC X i (cx x) =
      cupH (add_zero i) (cx x) (projC X 0 (one X)) := by
    refine good.test (fun b : Bool => (X, if b then i else 0))
      (fun f => f true (cx x) = cupH (add_zero i) (cx x) (f false (one X)))
      ?_ ?_ ?_ ?_ projOp proj_op
    · exact (map_zero (cupH (add_zero i) (cx x))).symm
    · intro g hg
      change act g X i (cx x) = cupH _ _ (act g X 0 (one X))
      rw [tensor_unit hg, cup_one]
      exact hx (asOp hg) rfl
    · intro f g hf hg
      simp only [Pi.add_apply, LinearMap.add_apply, hf, hg]
      exact (map_add (cupH (add_zero i) (cx x)) _ _).symm
    · intro a f hf
      simp only [Pi.smul_apply, LinearMap.smul_apply, hf]
      exact (map_smul (cupH (add_zero i) (cx x)) _ _).symm
  rw [projC_cx, ← cx_one, projC_cx, project_unit, cx_one, cup_one] at eq
  rw [← cx_inj _ _ eq]
  exact project_mem x

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back.Dense
