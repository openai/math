import OAI.RepresentationTheory.CurrentAlgebra.CurrentCoordinates

/-!
Evaluation on current modes describes one- and two-forms in the Chevalley–Eilenberg complex.
-/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

@[elab_as_elim] theorem induction_generators {A U : Type} [Ring A] [_root_.Algebra ℂ A]
    [AddCommGroup U] [Module ℂ U] {α : U →ₗ[ℂ] A} (g : Generates α)
    (a : A) {p : A → Prop}
    (scalar : ∀ c : ℂ, p (c • 1))
    (add : ∀ x y, p x → p y → p (x+y))
    (head : ∀ f x, p x → p (α f * x)) : p a := by
  suffices ∀ x, (∀ c : ℂ, p (c • x)) → ∀ c : ℂ, p (a*(c • x)) by
    simpa using this 1 scalar 1
  induction a using g.word with
  | scalar =>
    intro x hx c; rw [← Algebra.smul_def, smul_smul]; apply hx
  | add a b ih ih' =>
    intro x hx c; rw [add_mul]; exact add _ _ (ih x hx c) (ih' x hx c)
  | next a ih f =>
    intro x hx c; rw [mul_assoc, mul_smul_comm]
    exact ih _ (fun _ => by rw [← mul_smul_comm]; exact head _ _ (hx _)) c

variable {N K : Type} [Group N] [Group K] {R : DilationGroup N} {S : DilationGroup K}

abbrev CE (R : DilationGroup N) := R.Form True

abbrev cd (R : DilationGroup N) : CE R →ₗ[ℂ] CE R := (R.form True).d

theorem cd_head (f : R.O) (x : CE R) :
    cd R (R.tau True f * x) =
      cd R (R.tau True f) * x - R.tau True f * cd R x :=
  leibniz_tau f x

private theorem exists_contract (X : Tangent R) :
    ∃ d : CE R →ₗ[ℂ] CE R, (∀ f, d (R.tau True f) = X.val f • 1) ∧
      ∀ x y, d (x*y) = d x * y + flipSign (R.formGrading True) x * d y := by
  obtain ⟨l, hl⟩ := (tangentCondition_tangent X).factor
  obtain ⟨d, t, m⟩ := (R.freeFormAlgebra True).deriv ((R.algebraGrading True).auto minus) (.id ..)
    (l.smulRight 1) (fun _ a => by
      obtain ⟨f, rfl⟩ := R.generator_surj True a
      change ((_ : ℂ) • 1) * R.tau True f + flipSign (R.formGrading True) (R.tau True f) *
        ((_ : ℂ) • 1) = 0
      rw [R.tau_flip, smul_mul_assoc, one_mul, neg_mul, mul_smul_comm, mul_one, add_neg_cancel])
  exact ⟨d, fun f => (t _).trans (by rw [LinearMap.smulRight_apply, hl]), m⟩

private def contractOp (X : Tangent R) := (exists_contract X).choose

private theorem contractOp_one (X : Tangent R) : contractOp X 1 = 0 := by
  have e : flipSign (R.formGrading True) 1 = 1 := (R.algebraGrading True).scale_unit _
  simpa [contractOp, e] using (exists_contract X).choose_spec.2 1 1

private theorem contractOp_head (X : Tangent R) (f : R.O) (x : CE R) :
    contractOp X (R.tau True f * x) = X.val f • x - R.tau True f * contractOp X x := by
  rw [contractOp, (exists_contract X).choose_spec.2, (exists_contract X).choose_spec.1,
    R.tau_flip, neg_mul, smul_mul_assoc, one_mul, sub_eq_add_neg]

def contract : Tangent R →ₗ[ℂ] CE R →ₗ[ℂ] CE R where
  toFun := contractOp
  map_add' X Y := by
    refine LinearMap.ext (fun x => ?_)
    rw [LinearMap.add_apply]
    induction x using induction_generators (R.tau_gen True) with
    | scalar => simp [contractOp_one]
    | add => simp only [map_add, *]; abel
    | head => simp [contractOp_head, *, add_smul, mul_add]; abel
  map_smul' c X := by
    refine LinearMap.ext (fun x => ?_)
    rw [LinearMap.smul_apply, RingHom.id_apply]
    induction x using induction_generators (R.tau_gen True) with
    | scalar => simp [contractOp_one]
    | add => simp [*, smul_add]
    | head => simp [contractOp_head, *, smul_sub, smul_smul]

theorem contract_one (X : Tangent R) : contract X 1 = 0 := contractOp_one X

theorem contract_tau (X : Tangent R) (f : R.O) : contract X (R.tau True f) = X.val f • 1 :=
  (exists_contract X).choose_spec.1 f

theorem contract_mul (X : Tangent R) (x y : CE R) :
    contract X (x*y) = contract X x * y + flipSign (R.formGrading True) x * contract X y :=
  (exists_contract X).choose_spec.2 x y

theorem contract_head (X : Tangent R) (f : R.O) (x : CE R) :
    contract X (R.tau True f * x) = X.val f • x - R.tau True f * contract X x :=
  contractOp_head X f x

theorem HasWeight.contract_shift {X : Tangent R} {m : ℕ} (hx : HasWeight X m) :
    Shift (R.form True).toGrading (R.form True).toGrading (-bidegree 1 m) (contract X) := by
  refine (R.tau_gen True).deriv_shift (R.tau_graded True)
    (show (R.algebraGrading True).PreservesGrading (R.algebraGrading True) ((R.algebraGrading True).auto minus)
      from scale_graded _ _)
    (R.algebraGrading True).maps_id (contract_mul X) ?_
  intro i f hf
  rw [LinearMap.comp_apply, contract_tau]
  by_cases e : i - step = loopDegree m
  · rw [sub_eq_iff_eq_add.mp e, bidegree_up, add_neg_cancel]
    exact Submodule.smul_mem _ _ (R.algebraGrading True).unit
  · rw [hx (mem_shiftGrading.mp hf) e, zero_smul]; exact Submodule.zero_mem _

abbrev ceMap {p : N →* K} (h : R.DilationMap S p) : CE S →ₐ[ℂ] CE R :=
  h.formMap id

theorem ceMap_tau {p : N →* K} (h : R.DilationMap S p) (f : S.O) :
    ceMap h (S.tau True f) = R.tau True (h.reg.pull f) :=
  h.formMap_tau id f

theorem contract_ceMap {p : N →* K} (h : R.DilationMap S p) (X : Tangent R) (x : CE S) :
    contract X (ceMap h x) = ceMap h (contract (pushforward h X) x) := by
  induction x using induction_generators (S.tau_gen True) with
  | scalar => simp [contract_one]
  | add => simp [*]
  | head => simp [contract_head, pushforward_val, *]

theorem contract_skew (X Y : Tangent R) (x : CE R) :
    contract X (contract Y x) = -contract Y (contract X x) := by
  induction x using induction_generators (R.tau_gen True) with
  | scalar => simp [contract_one]
  | add => simp only [map_add, *]; abel
  | head => simp only [contract_head, map_sub, map_smul, *, mul_neg]; abel

theorem contract_cd_head (X : Tangent R) (f : R.O) (x : CE R) :
    contract X (cd R (R.tau True f) * x) =
      -(R.tau True (adjointDiff X f) * x) + cd R (R.tau True f) * contract X x := by
  obtain ⟨_, _, a, b, h⟩ := R.regular.coproductExpansion f
  rw [cd, R.d_tau True h, adjointDiff, LinearMap.sub_apply, dL_on _ h, dR_on _ h]
  simp only [map_sub, map_sum, Finset.sum_mul, sub_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, contract_head, contract_head]
  simp only [map_smul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
  abel

def lieDerivative (X : Tangent R) : CE R →ₗ[ℂ] CE R :=
  contract X ∘ₗ cd R + cd R ∘ₗ contract X

theorem contract_cd (X : Tangent R) (x : CE R) :
    contract X (cd R x) = lieDerivative X x - cd R (contract X x) :=
  (add_sub_cancel_right ..).symm

theorem lieDerivative_one (X : Tangent R) : lieDerivative X 1 = 0 := by
  simp [lieDerivative, contract_one]

theorem lieDerivative_head (X : Tangent R) (f : R.O) (x : CE R) :
    lieDerivative X (R.tau True f * x) =
      R.tau True f * lieDerivative X x - R.tau True (adjointDiff X f) * x := by
  simp only [lieDerivative, LinearMap.add_apply, LinearMap.comp_apply, cd_head, map_sub,
      contract_cd_head,
    contract_head, map_smul, mul_add]
  abel

theorem contract_lieDerivative (X Y : Tangent R) (x : CE R) :
    contract Y (lieDerivative X x) = lieDerivative X (contract Y x) -
      contract (tangentBracket X Y) x := by
  induction x using induction_generators (R.tau_gen True) with
  | scalar => simp [contract_one, lieDerivative_one]
  | add => simp only [map_add, *]; abel
  | head => simp only [lieDerivative_head, contract_head, map_sub, map_smul, tangentBracket_val, *, mul_sub]; abel

end

end OAI.RepresentationTheory.CurrentAlgebra

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

variable {N K : Type} [Group N] [Group K] {R : DilationGroup N} {S : DilationGroup K}

def augmentation (R : DilationGroup N) : CE R →ₐ[ℂ] ℂ :=
  R.formLift True 0 (by constructor <;> simp) (by simp)

theorem augmentation_tau (f : R.O) : augmentation R (R.tau True f) = 0 := by simp [augmentation]

theorem augmentation_cd (x : CE R) : augmentation R (cd R x) = 0 := by
  induction x using induction_generators (R.tau_gen True) with
  | scalar => simp
  | add => simp [*]
  | head f x _ =>
    obtain ⟨_, _, _, _, h⟩ := R.regular.coproductExpansion f
    rw [cd_head, cd, R.d_tau True h]
    simp [augmentation_tau]

theorem augmentation_lieDerivative (X : Tangent R) (x : CE R) :
    augmentation R (lieDerivative X x) = 0 := by
  induction x using induction_generators (R.tau_gen True) with
  | scalar => simp [lieDerivative_one]
  | add => simp [*]
  | head => simp [lieDerivative_head, augmentation_tau]

theorem augmentation_degree (h : R.Positive) {i : Degree} {x : CE R}
    (hx : x ∈ (R.form True).component i) : i ≠ 0 → augmentation R x = 0 :=
  positive_word h hx (P := fun i x => i ≠ 0 → augmentation R x = 0)
    (by simp) (by simp) (fun _ _ _ a b e => by rw [map_add, a e, b e, add_zero])
    (by simp [augmentation_tau])

/-- Evaluation on ordered tuple of speeds. -/
def evalForm : List (Tangent R) → Dual ℂ (CE R)
  | [] => (augmentation R).toLinearMap
  | X :: l => evalForm l ∘ₗ contract X

variable (X Y Z W : Tangent R) (l : List (Tangent R))

theorem evalForm_nil (x : CE R) : evalForm [] x = augmentation R x := rfl

theorem evalForm_cons (x : CE R) : evalForm (X :: l) x = evalForm l (contract X x) := rfl

theorem evalForm_swap (x : CE R) :
    evalForm (X :: Y :: l) x = - evalForm (Y :: X :: l) x := by
  rw [evalForm_cons, evalForm_cons, contract_skew, map_neg]; rfl

theorem evalForm_swap' (x : CE R) :
    evalForm (X :: Y :: Z :: l) x = - evalForm (X :: Z :: Y :: l) x :=
  evalForm_swap _ _ _ (contract X x)

theorem evalForm_cycle (x : CE R) :
    evalForm [X, Y, Z] x = evalForm [Z, X, Y] x := by
  rw [evalForm_swap', evalForm_swap X, neg_neg]

theorem evalForm_tau (f : R.O) : evalForm [X] (R.tau True f) = X.val f := by
  simp [evalForm_cons, contract_tau, evalForm_nil]

theorem evalForm_d₂ (x : CE R) :
    evalForm [X, Y] (cd R x) = -evalForm [tangentBracket X Y] x := by
  simp only [evalForm_cons, evalForm_nil, contract_cd, map_sub, contract_lieDerivative,
      augmentation_lieDerivative, augmentation_cd]
  abel

theorem evalForm_d₃ (x : CE R) :
    evalForm [X, Y, Z] (cd R x) =
      evalForm [X, tangentBracket Y Z] x - evalForm [Y, tangentBracket X Z] x +
        evalForm [Z, tangentBracket X Y] x := by
  rw [evalForm_swap Z]
  simp only [evalForm_cons, evalForm_nil, contract_cd, map_sub, contract_lieDerivative,
      augmentation_lieDerivative, augmentation_cd]
  abel

theorem evalForm_d₄ (x : CE R) :
    evalForm [X, Y, Z, W] (cd R x) =
      -evalForm [tangentBracket X Y, Z, W] x - evalForm [Y, tangentBracket X Z, W] x -
        evalForm [Y, Z, tangentBracket X W] x -
      evalForm [X, Y, tangentBracket Z W] x + evalForm [X, Z, tangentBracket Y W] x +
        evalForm [X, tangentBracket Y Z, W] x := by
  simp only [evalForm_cons, evalForm_nil, contract_cd, map_sub, contract_lieDerivative,
      augmentation_lieDerivative, augmentation_cd]
  abel

theorem evalForm_ceMap {p : N →* K} (h : R.DilationMap S p) (l : List (Tangent R)) (x : CE S) :
    evalForm l (ceMap h x) = evalForm (l.map (pushforward h)) x := by
  induction l generalizing x with
  | nil =>
    exact AlgHom.congr_fun (show (augmentation R).comp (ceMap h) = augmentation S from
      (S.tau_gen True).ext (by simp [augmentation_tau])) x
  | cons X l ih => rw [List.map_cons, evalForm_cons, evalForm_cons, contract_ceMap, ih]

theorem evalForm_mul {m n : ℕ} (h : R.Positive) (X Y : Tangent R)
    {x y : CE R} (hx : x ∈ Component R True 1 m) (hy : y ∈ Component R True 1 n) :
    evalForm [X, Y] (x*y) =
      evalForm [X] x * evalForm [Y] y - evalForm [X] y * evalForm [Y] x := by
  obtain ⟨f, _, rfl⟩ := component_one h hx
  obtain ⟨g, _, rfl⟩ := component_one h hy
  rw [evalForm_cons, contract_head, contract_tau, mul_smul_comm, mul_one]
  simp [evalForm_tau]

variable {m d : ℕ}

private def wedgeGenerator (R : DilationGroup N) : R.O ⊗[ℂ] CE R →ₗ[ℂ] CE R :=
  TensorProduct.lift ((LinearMap.mul ℂ _) ∘ₗ R.tau True)

private theorem wedgeGenerator_tmul (f : R.O) (x : CE R) :
    wedgeGenerator R (f ⊗ₜ[ℂ] x) = R.tau True f * x := rfl

private theorem wedgeGenerator_mul (t : R.O ⊗[ℂ] CE R) (x : CE R) :
    wedgeGenerator R (TensorProduct.map LinearMap.id ((LinearMap.mul ℂ _).flip x) t) =
      wedgeGenerator R t * x ∧
    ∀ l : Dual ℂ R.O,
      contractLeft l (TensorProduct.map LinearMap.id ((LinearMap.mul ℂ _).flip x) t) =
        contractLeft l t * x := by
  induction t with
  | tmul => simp [wedgeGenerator_tmul, mul_assoc]
  | add _ _ ih ih' => simp [ih,ih',add_mul]

private theorem exists_contraction_tensor (h : R.Positive) {x : CE R}
    (hx : x ∈ Component R True d m) :
    ∃ t, wedgeGenerator R t = (d : ℂ) • x ∧ ∀ X : Tangent R, contractLeft X.val t =
      contract X x := by
  induction d generalizing x m with
  | zero =>
    obtain ⟨c, rfl⟩ := component_zero h hx
    exact ⟨0, by simp [contract_one]⟩
  | succ d ih =>
    let p (x : CE R) := ∃ t, wedgeGenerator R t = (↑(d+1 : ℕ) : ℂ) • x ∧
      ∀ X : Tangent R, contractLeft X.val t = contract X x
    refine component_induction h hx (P := p) ⟨0, by simp⟩ ?_ ?_
    · rintro x y ⟨s, e, q⟩ ⟨t, e', q'⟩
      exact ⟨s+t, by rw [map_add, e, e', smul_add], fun X => by rw [map_add, map_add, q, q']⟩
    · intro a b _ _ y hy _ f _
      obtain ⟨t, e, q⟩ := ih hy
      refine ⟨TensorProduct.map LinearMap.id ((LinearMap.mul ℂ _).flip (R.tau True f)) t +
        f ⊗ₜ[ℂ] flipSign (R.formGrading True) y, ?_, ?_⟩
      · rw [map_add, (wedgeGenerator_mul t (R.tau True f)).1, wedgeGenerator_tmul, e,
          R.tau_signElement True trivial, flipSign_flipSign, Nat.cast_add, Nat.cast_one,
          add_smul, one_smul, smul_mul_assoc]
      · intro X
        rw [map_add, (wedgeGenerator_mul t (R.tau True f)).2, q, contractLeft_tmul, contract_mul,
            contract_tau, mul_smul_comm, mul_one]

private theorem wedgeGenerator_vanish (t : R.O ⊗[ℂ] CE R)
    (h : ∀ r : Dual ℂ (CE R), R.tau True (contractRight r t) = 0) :
    wedgeGenerator R t = 0 := by
  obtain ⟨s, e⟩ := tensor_split_right (Basis.ofVectorSpace ℂ _) t
  rw [e s le_rfl]
  simp [wedgeGenerator_tmul, h]

namespace Generators

variable {s : Generators R}

theorem SeparatesPrimitives.detect_all (hs : s.SeparatesPrimitives) (f : R.O)
    (h : ∀ n t, (s.iteratedTangentBracket n t).val f = 0) : R.tau True f = 0 := by
  refine R.levels.induction_proj (fun g => R.tau True g = 0)
    (map_zero _) (fun _ _ a b => by rw [map_add, a, b, add_zero]) f (fun i => ?_)
  by_cases z : R.levels.proj i f = 0
  · rw [z, map_zero]
  obtain ⟨n, rfl⟩ := R.within (proj_in _ i f) z
  cases n with
  | zero =>
    rw [← R.positive_scalar hs.positive (proj_in _ (loopDegree (0 : ℕ)) f), map_smul,
      R.tau_one, smul_zero]
  | succ n =>
    exact hs.detect (proj_in ..) (fun t => by rw [(s.iteratedTangentBracket_weight _ t).proj, h])

theorem SeparatesPrimitives.by_contract (hs : s.SeparatesPrimitives) {x : CE R}
    (hx : x ∈ Component R True (d+1) m)
    (h : ∀ n t, contract (s.iteratedTangentBracket n t) x = 0) : x = 0 := by
  obtain ⟨t, e, q⟩ := exists_contraction_tensor hs.positive hx
  have z : wedgeGenerator R t = 0 :=
    wedgeGenerator_vanish t (fun r => hs.detect_all _ (fun n u => by
    rw [contractions_commute, q, h, map_zero]))
  rw [e] at z
  exact (smul_eq_zero.mp z).resolve_left (by exact_mod_cast Nat.succ_ne_zero d)

end Generators

/-- Tuple with prescribed degree and weight sum. -/
inductive WeightedList (p : ℕ → Tangent R → Prop) : ℕ → ℕ → List (Tangent R) → Prop
  | nil : WeightedList p 0 0 []
  | cons {a b d : ℕ} {X : Tangent R} {l : List (Tangent R)}
      (head : p a X) (tail : WeightedList p d b l) : WeightedList p (d+1) (a+b) (X :: l)

theorem evalForm_degree (h : R.Positive) {l : List (Tangent R)}
    (hl : WeightedList (fun a X => HasWeight X a) d m l)
    {i : Degree} {x : CE R} (hx : x ∈ (R.form True).component i) :
    i ≠ bidegree d m → evalForm l x = 0 := by
  induction hl generalizing i x with
  | nil => exact augmentation_degree h hx
  | @cons a b d X l hu _ ih =>
    intro ne
    apply ih (hu.contract_shift hx)
    rw [← sub_eq_add_neg, Ne, sub_eq_iff_eq_add, bidegree_add, add_comm b]
    exact ne

namespace Generators

theorem SeparatesPrimitives.by_evalForm {s : Generators R} (hs : s.SeparatesPrimitives)
    (p : ℕ → Tangent R → Prop) (all : ∀ n t, p (n+1) (s.iteratedTangentBracket n t))
    {x : CE R} (hx : x ∈ Component R True d m)
    (h : ∀ l, WeightedList p d m l → evalForm l x = 0) : x = 0 := by
  induction d generalizing m x with
  | zero =>
    by_contra ne
    obtain rfl := (component_support hs.positive hx ne).2 rfl
    obtain ⟨c, rfl⟩ := component_zero hs.positive hx
    have : c = 0 := by simpa [evalForm_nil] using h [] .nil
    simp [this] at ne
  | succ d ih =>
    refine hs.by_contract hx (fun n t => ?_)
    by_contra ne
    have hc := (s.iteratedTangentBracket_weight n t).contract_shift hx
    obtain ⟨e, b, eq, _⟩ := positive_component hs.positive True hc ne
    rw [eq] at hc
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add, bidegree_add, bidegree_inj, Nat.succ.injEq,
      add_comm b] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ne (ih hc (fun l hl => h _ (.cons (all n t) hl)))

theorem SeparatesPrimitives.ce_inj {r : Generators S} (hr : r.SeparatesPrimitives)
    {p : N →* K} (h : R.DilationMap S p) {s : Generators R}
    (ok : ∀ v, pushforward h (s.tangentMap v) = r.tangentMap v) :
    Function.Injective (ceMap h) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  refine (S.form True).induction_proj (fun y => y = 0) rfl
    (fun _ _ a b => by rw [a, b, add_zero]) x (fun i => ?_)
  have z : ceMap h ((S.form True).proj i x) = 0 :=
    ((h.dmap id).graded.proj i x).trans (by
      change (R.form True).proj _ (ceMap h x) = 0
      rw [e, map_zero])
  by_contra ne
  obtain ⟨d, m, rfl, _⟩ := positive_component hr.positive True (proj_in _ _ x) ne
  let lifted (_ : ℕ) (Y : Tangent S) := ∃ X, pushforward h X = Y
  have lift_list {d m l} (hl : WeightedList lifted d m l) :
      ∃ k : List (Tangent R), k.map (pushforward h) = l := by
    induction hl with
    | nil => exact ⟨[],rfl⟩
    | cons ha _ ih =>
      obtain ⟨X, rfl⟩ := ha
      obtain ⟨k, rfl⟩ := ih
      exact ⟨X :: k, rfl⟩
  refine ne (hr.by_evalForm lifted (fun _ _ => ⟨_, pushforward_iteratedTangentBracket h ok ..⟩)
    (proj_in ..) (fun l hl => ?_))
  obtain ⟨k, rfl⟩ := lift_list hl
  rw [← evalForm_ceMap, z, map_zero]

theorem SeparatesPrimitives.d_inj {s : Generators R} (hs : s.SeparatesPrimitives) (hm : 1 < m)
    {x : CE R}
    (hx : x ∈ Component R True 1 m) (cycle : cd R x = 0) : x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 2] at hx
  obtain ⟨f, hf, rfl⟩ := component_one hs.positive hx
  refine hs.detect hf (fun t => ?_)
  rw [← evalForm_tau, iteratedTangentBracket, ← neg_eq_zero, ← evalForm_d₂, cycle, map_zero]

end Generators

end

end OAI.RepresentationTheory.CurrentAlgebra

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

variable {O : CoordinateRing FreeGroupOnNonzeroMatrices}

def EquivariantCoordinates.joint (k : EquivariantCoordinates O) :
    ReductiveAction k.dilationGroup (coord True) where
  positive := k.positive
  reductive := reductive _
  ad := conjugation
  reg_ad := k.reg_conjugation
  ad_one := conjugation_one
  ad_mul := conjugation_mul
  ad_dilate := conjugation_dilation

abbrev EquivariantCoordinates.formAction (k : EquivariantCoordinates O) := k.joint.forms True

theorem EquivariantCoordinates.formAction_component (k : EquivariantCoordinates O) (g : G) {d m : ℕ}
    {x : CE k.dilationGroup}
    (hx : x ∈ Component k.dilationGroup True d m) : k.formAction g x ∈
      Component k.dilationGroup True d m :=
  ((k.joint.arrow g⁻¹).dmap id).graded hx

theorem EquivariantCoordinates.formAction_cd (k : EquivariantCoordinates O) (g : G)
    (x : CE k.dilationGroup) :
    k.formAction g (cd k.dilationGroup x) = cd k.dilationGroup (k.formAction g x) :=
  ((k.joint.arrow g⁻¹).dmap id).d x

theorem currentCoordinates_joint :
    equivariantCoordinates_currentCoordinates.joint.Maps GL2Jet.split.reductiveAction jet (.id _) :=
  ⟨currentCoordinates_arrow, IsRegular.id, jet_conjugation⟩

theorem pushforward_conjugation (k : EquivariantCoordinates O) (g : G) (v : TracelessMatrix) :
    pushforward (k.joint.arrow g) (k.generators.tangentMap v) = k.generators.tangentMap
      (adj g v) := by
  refine (pushforward_firstTangent _ k.positive k.positive _).trans ?_
  change firstTangent k.positive (conjugation g (γ v)) = _
  rw [conjugation_γ]
  rfl

theorem conjugation_mode (g : G) {m : ℕ} (hm : 0 < m) (v : TracelessMatrix) :
    pushforward (equivariantCoordinates_currentCoordinates.joint.arrow g) (mode m v) =
      mode m (adj g v) := by
  cases m with
  | zero => omega
  | succ m =>
    clear hm
    have one (x : TracelessMatrix) :
        pushforward (equivariantCoordinates_currentCoordinates.joint.arrow g) (mode 1 x) =
          mode 1 (adj g x) := by
      rw [mode_one, mode_one, pushforward_conjugation]
    induction m generalizing v with
    | zero => apply one
    | succ m ih =>
      induction v using on_bracket with
      | base x y =>
        have c := tangentBracket_mode (Nat.succ_pos m) (Nat.succ_pos 0)
        rw [adj_bracket, ← c, ← c, pushforward_tangentBracket, ih, one]
      | add => simp [*]

abbrev CurrentForms := CE currentGroup

abbrev CurrentComponent := Component currentGroup True

private def evalNext {U : Type} [AddCommGroup U] [Module ℂ U] (i : ℕ)
    (l : CurrentForms →ₗ[ℂ] U) : CurrentForms →ₗ[ℂ] TracelessMatrix →ₗ[ℂ] U :=
  (contract ∘ₗ mode i).flip.compr₂ l

def evalOne (i : ℕ) : CurrentForms →ₗ[ℂ] Dual ℂ TracelessMatrix :=
  evalNext i (augmentation currentGroup).toLinearMap

def evalTwo (i j : ℕ) : CurrentForms →ₗ[ℂ] TracelessMatrix →ₗ[ℂ] Dual ℂ TracelessMatrix :=
  evalNext i (evalOne j)

def evalThree (i j k : ℕ) :
    CurrentForms →ₗ[ℂ] TracelessMatrix →ₗ[ℂ] TracelessMatrix →ₗ[ℂ] Dual ℂ TracelessMatrix :=
  evalNext i (evalTwo j k)

theorem evalOne_evalForm (i : ℕ) (c : CurrentForms) (x : TracelessMatrix) :
    evalOne i c x = evalForm [mode i x] c := rfl

theorem evalTwo_evalForm (i j : ℕ) (c : CurrentForms) (x y : TracelessMatrix) :
    evalTwo i j c x y = evalForm [mode i x, mode j y] c := rfl

theorem evalThree_evalForm (i j k : ℕ) (c : CurrentForms) (x y z : TracelessMatrix) :
    evalThree i j k c x y z = evalForm [mode i x, mode j y, mode k z] c := rfl

variable {i j k d m : ℕ} {c : CurrentForms}

theorem evalOne_zero (hc : c ∈ CurrentComponent 1 m) (h : m ≠ i) (x : TracelessMatrix) :
    evalOne i c x = 0 :=
  evalForm_degree equivariantCoordinates_currentCoordinates.positive
    (.cons (hasWeight_mode i x) .nil) hc
    (fun e => h (bidegree_inj.mp e).2)

theorem evalTwo_swap (i j : ℕ) (c : CurrentForms) (x y : TracelessMatrix) :
    evalTwo i j c x y = -evalTwo j i c y x :=
  evalForm_swap _ _ [] _

theorem evalThree_swap (i j k : ℕ) (c : CurrentForms) (x y z : TracelessMatrix) :
    evalThree i j k c x y z = -evalThree j i k c y x z :=
  evalForm_swap _ _ [_] _

theorem evalThree_cycle (i j k : ℕ) (c : CurrentForms) (x y z : TracelessMatrix) :
    evalThree i j k c x y z = evalThree k i j c z x y :=
  evalForm_cycle _ _ _ _

theorem evalOne_formAction (hi : 0 < i) (g : G) (c : CurrentForms) (x : TracelessMatrix) :
    evalOne i (equivariantCoordinates_currentCoordinates.formAction g c) x =
      evalOne i c (adj g⁻¹ x) := by
  refine (evalForm_ceMap (equivariantCoordinates_currentCoordinates.joint.arrow g⁻¹)
      [mode i x] c).trans ?_
  rw [List.map_cons, conjugation_mode _ hi]
  rfl

theorem evalTwo_formAction (hi : 0 < i) (hj : 0 < j) (g : G) (c : CurrentForms)
    (x y : TracelessMatrix) :
    evalTwo i j (equivariantCoordinates_currentCoordinates.formAction g c) x y =
      evalTwo i j c (adj g⁻¹ x) (adj g⁻¹ y) := by
  refine (evalForm_ceMap (equivariantCoordinates_currentCoordinates.joint.arrow g⁻¹)
      [mode i x, mode j y] c).trans ?_
  simp only [List.map_cons, conjugation_mode _ hi, conjugation_mode _ hj]
  rfl

theorem evalThree_formAction (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (g : G) (c : CurrentForms)
    (x y z : TracelessMatrix) :
    evalThree i j k (equivariantCoordinates_currentCoordinates.formAction g c) x y z =
      evalThree i j k c (adj g⁻¹ x) (adj g⁻¹ y) (adj g⁻¹ z) := by
  refine (evalForm_ceMap (equivariantCoordinates_currentCoordinates.joint.arrow g⁻¹)
      [mode i x, mode j y, mode k z] c).trans ?_
  simp only [List.map_cons, conjugation_mode _ hi, conjugation_mode _ hj, conjugation_mode _ hk]
  rfl

theorem evalTwo_d (hi : 0 < i) (hj : 0 < j) (c : CurrentForms) (x y : TracelessMatrix) :
    evalTwo i j (cd currentGroup c) x y = -evalOne (i+j) c (bracket x y) := by
  rw [evalTwo_evalForm, evalForm_d₂, tangentBracket_mode hi hj]
  rfl

theorem evalThree_cd (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (c : CurrentForms)
    (x y z : TracelessMatrix) :
    evalThree i j k (cd currentGroup c) x y z =
      evalTwo i (j+k) c x (bracket y z) - evalTwo j (i+k) c y (bracket x z) +
        evalTwo k (i+j) c z (bracket x y) := by
  rw [evalThree_evalForm, evalForm_d₃, tangentBracket_mode hi hj, tangentBracket_mode hi hk,
      tangentBracket_mode hj hk]
  rfl

theorem three_cocycle_identity {l : ℕ} (cycle : cd currentGroup c = 0)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (x y z w : TracelessMatrix) :
    - evalThree (i+j) k l c (bracket x y) z w - evalThree j (i+k) l c y (bracket x z) w -
      evalThree j k (i+l) c y z (bracket x w) - evalThree i j (k+l) c x y (bracket z w) +
      evalThree i k (j+l) c x z (bracket y w) + evalThree i (j+k) l c x (bracket y z) w = 0 := by
  have e := evalForm_d₄ (mode i x) (mode j y) (mode k z) (mode l w) c
  rw [cycle, map_zero, tangentBracket_mode hi hj, tangentBracket_mode hi hk,
      tangentBracket_mode hi hl,
    tangentBracket_mode hk hl, tangentBracket_mode hj hl, tangentBracket_mode hj hk] at e
  exact e.symm

private theorem by_mode (hc : c ∈ CurrentComponent d m)
    (h : ∀ l, WeightedList (fun a X => 0 < a ∧ ∃ v, X = mode a v) d m l → evalForm l c = 0) :
    c = 0 :=
  equivariantCoordinates_currentCoordinates.separatesPrimitives.by_evalForm _
    (fun _ _ => ⟨Nat.succ_pos _, _, iteratedTangentBracket_mode ..⟩) hc h

theorem by_evalOne (hc : c ∈ CurrentComponent 1 m) (h : ∀ x, evalOne m c x = 0) : c = 0 := by
  refine by_mode hc ?_
  intro _ l
  cases l with
  | cons hx l =>
    obtain ⟨_, x, rfl⟩ := hx
    cases l
    exact h x

theorem ext_evalTwo (hc : c ∈ CurrentComponent 2 m)
    (h : ∀ i j, 0 < i → 0 < j → i+j = m → ∀ x y, evalTwo i j c x y = 0) : c = 0 := by
  refine by_mode hc ?_
  intro _ l
  cases l with
  | cons hx l =>
    obtain ⟨hi, x, rfl⟩ := hx
    cases l with
    | cons hy l =>
      obtain ⟨hj, y, rfl⟩ := hy
      cases l
      exact h _ _ hi hj rfl x y

theorem by_evalThree (hc : c ∈ CurrentComponent 3 m)
    (h : ∀ i j k, 0 < i → 0 < j → 0 < k → i+j+k = m →
      ∀ x y z, evalThree i j k c x y z = 0) : c = 0 := by
  refine by_mode hc ?_
  intro _ l
  cases l with
  | cons hx l =>
    obtain ⟨hi, x, rfl⟩ := hx
    cases l with
    | cons hy l =>
      obtain ⟨hj, y, rfl⟩ := hy
      cases l with
      | cons hz l =>
        obtain ⟨hk, z, rfl⟩ := hz
        cases l
        exact h _ _ _ hi hj hk (add_assoc ..) x y z

theorem evalOne_surj (hm : 0 < m) (l : Dual ℂ TracelessMatrix) :
    ∃ c ∈ CurrentComponent 1 m, evalOne m c = l := by
  have le : (mode m).ker ≤ l.ker := by
    rw [LinearMap.ker_eq_bot.mpr (mode_inj hm)]
    exact bot_le
  obtain ⟨f, hf⟩ :=
    Generators.interpolate (tangentSpace currentGroup).subtype Subtype.val_injective (mode m) l le
  refine ⟨_, component_tau True (proj_in _ _ f), LinearMap.ext fun x => ?_⟩
  rw [evalOne_evalForm, evalForm_tau, (hasWeight_mode m x).proj]
  exact hf x

private theorem exists_dualMode (hm : 0 < m) :
    ∃ p : TracelessMatrix →ₗ[ℂ] CurrentForms, ∀ x, p x ∈ CurrentComponent 1 m ∧ evalOne m (p x) =
      traceForm x := by
  obtain ⟨r, hr⟩ := section_surj (evalOne m ∘ₗ (CurrentComponent 1 m).subtype) (fun l => by
    obtain ⟨c, hc, e⟩ := evalOne_surj hm l; exact ⟨⟨c, hc⟩, e⟩)
  exact ⟨(CurrentComponent 1 m).subtype ∘ₗ r ∘ₗ traceForm, fun x => ⟨(r _).property, hr _⟩⟩

def dualMode (m : ℕ) : TracelessMatrix →ₗ[ℂ] CurrentForms :=
  if hm : 0 < m then (exists_dualMode hm).choose else 0

theorem currentComponent_dualMode (m : ℕ) (x : TracelessMatrix) :
    dualMode m x ∈ CurrentComponent 1 m := by
  unfold dualMode
  split
  next h => exact ((exists_dualMode h).choose_spec x).1
  exact Submodule.zero_mem _

theorem evalOne_dualMode (hi : 0 < i) (x : TracelessMatrix) :
    evalOne i (dualMode i x) = traceForm x := by
  rw [dualMode, dite_eq_left hi]
  exact ((exists_dualMode hi).choose_spec x).2

theorem dualMode_span (hi : 0 < i) (hc : c ∈ CurrentComponent 1 i) : ∃ x, dualMode i x = c := by
  obtain ⟨x, hx⟩ := traceForm_surjective (evalOne i c)
  refine ⟨x, sub_eq_zero.mp (by_evalOne
    (Submodule.sub_mem _ (currentComponent_dualMode _ _) hc) (fun y => ?_))⟩
  rw [map_sub, evalOne_dualMode hi, hx, sub_self]
  rfl

theorem maps_dualMode (hi : 0 < i) :
    adj.Intertwines equivariantCoordinates_currentCoordinates.formAction (dualMode i) := by
  intro g x
  refine sub_eq_zero.mp (by_evalOne (Submodule.sub_mem _
    (currentComponent_dualMode _ _) (equivariantCoordinates_currentCoordinates.formAction_component g (currentComponent_dualMode _ _))) (fun y => ?_))
  rw [map_sub, LinearMap.sub_apply, evalOne_formAction hi, evalOne_dualMode hi, evalOne_dualMode hi,
    ← traceForm_adj g x, RationalRep.apply_inv_apply, sub_self]

theorem evalTwo_mul {a b : CurrentForms} {k l : ℕ} (ha : a ∈ CurrentComponent 1 k)
    (hb : b ∈ CurrentComponent 1 l)
    (i j : ℕ) (x y : TracelessMatrix) :
    evalTwo i j (a*b) x y =
      evalOne i a x * evalOne j b y - evalOne i b x * evalOne j a y :=
  evalForm_mul equivariantCoordinates_currentCoordinates.positive _ _ ha hb

end

end OAI.RepresentationTheory.CurrentAlgebra
