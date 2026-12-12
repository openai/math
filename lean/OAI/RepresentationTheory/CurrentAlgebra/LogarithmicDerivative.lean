import OAI.RepresentationTheory.CurrentAlgebra.PrimitiveCoordinates
import OAI.RepresentationTheory.Graded.CobarDifferential

/-!
The Euler derivation and its left and right logarithmic derivatives on graded coordinate rings.
-/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2

open OAI.Algebra.BigradedComplex Graded

def bidegree (d m : ℕ) : Degree := ofDiagonal d (2*(m : ℤ))

theorem δ_bidegree (d m : ℕ) : totalDegree (bidegree d m) = d := by simp [bidegree]

theorem bidegree_Q (d m : ℕ) : (bidegree d m).2 = 2 * (m : ℤ) := rfl

theorem bidegree_inj {d m e n : ℕ} :
    bidegree d m = bidegree e n ↔ d = e ∧ m = n := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h₁ := congrArg totalDegree h
  have h₂ := congrArg Prod.snd h
  simp only [δ_bidegree, bidegree_Q] at h₁ h₂
  omega

theorem bidegree_zero : bidegree 0 0 = 0 := rfl

theorem bidegree_loop (m : ℕ) : bidegree 0 m = loopDegree m := rfl

theorem bidegree_add (d m e n : ℕ) : bidegree d m + bidegree e n = bidegree (d+e) (m+n) := by
  simp [bidegree, ofDiagonal_add, mul_add]

theorem bidegree_step (d m : ℕ) : bidegree d m + step = bidegree (d+1) m :=
  bidegree_add d m 1 0

theorem bidegree_up (m : ℕ) : loopDegree m + step = bidegree 1 m := bidegree_step 0 m

variable {N : Type} [Group N] {R : DilationGroup N} {p : Prop} {d m : ℕ}

/-- Form degree (cohomological d, weight m). -/
abbrev Component (R : DilationGroup N) (p : Prop) (d m : ℕ) :=
  (R.form p).component (bidegree d m)

theorem component_tau (p : Prop) {f : R.O} (hf : f ∈ weightSpace R m) :
    R.tau p f ∈ Component R p 1 m := by
  unfold Component
  rw [← bidegree_up]; exact R.tau_shift p hf

theorem component_d {x : R.Form p} (hx : x ∈ Component R p d m) :
    (R.form p).d x ∈ Component R p (d+1) m := by
  unfold Component
  rw [← bidegree_step]; exact (R.form p).d_mem hx

theorem component_mul {x y : R.Form p} {e n : ℕ} (hx : x ∈ Component R p d m)
    (hy : y ∈ Component R p e n) : x * y ∈ Component R p (d+e) (m+n) := by
  unfold Component; rw [← bidegree_add]; exact (R.form p).mul_mem hx hy

/-- Word induction in positive coordinates. -/
theorem positive_word (h : R.Positive) {i : Degree} {x : R.Form p} (hx : x ∈ (R.form p).component i)
    {P : Degree → R.Form p → Prop}
    (scalar : ∀ c : ℂ, P 0 (c • 1))
    (zero : ∀ i, P i 0) (add : ∀ i x y, P i x → P i y → P i (x+y))
    (next : ∀ j, ∀ y ∈ (R.form p).component j, y ≠ 0 → P j y →
      ∀ n : ℕ, 0 < n → ∀ f ∈ weightSpace R n,
        P (j + bidegree 1 n) (y * R.tau p f)) : P i x := by
  refine (R.tau_gen p).word_degree (R.tau_graded p) i x hx (P := P)
    (fun c => by rw [Algebra.algebraMap_eq_smul_one]; exact scalar c) zero add ?_
  intro j y hy ih k f hf
  by_cases z : y = 0
  · rw [z, zero_mul]; exact zero _
  by_cases z' : f = 0
  · rw [z', map_zero, mul_zero]; exact zero _
  obtain ⟨n, e⟩ := R.within (mem_shiftGrading.mp hf) z'
  have hn : f ∈ weightSpace R n := by unfold weightSpace; rw [← e]; exact mem_shiftGrading.mp hf
  rw [sub_eq_iff_eq_add.mp e, bidegree_up]
  by_cases eq : n = 0
  · subst n
    have sc := R.positive_scalar h
      (by simpa only [weightSpace, Nat.cast_zero, loop_zero] using hn : f ∈ R.levels.component 0)
    rw [← sc, map_smul, DilationGroup.tau_one, smul_zero, mul_zero]
    exact zero _
  exact next j y hy z ih n (Nat.pos_of_ne_zero eq) f hn

theorem positive_component (h : R.Positive) (p : Prop) :
    SupportedIn (R.form p).toGrading fun i => ∃ a b, i = bidegree a b ∧ a ≤ b ∧
      (a = 0 → b = 0) := by
  intro i x hx
  refine positive_word h hx (P := fun i y => y ≠ 0 → ∃ a b, i = bidegree a b ∧ a ≤ b ∧
      (a = 0 → b = 0))
    (fun _ _ => ⟨0, 0, rfl, le_rfl, id⟩) (fun _ z => (z rfl).elim) ?_ ?_
  · intro i x y ih ih' z
    by_cases e : x = 0
    · exact ih' (by simpa [e] using z)
    exact ih e
  · intro i y _ z ih n hn _ _ _
    obtain ⟨a, b, rfl, hab, _⟩ := ih z
    exact ⟨_, _, bidegree_add .., by omega, by omega⟩

theorem component_support (h : R.Positive) {x : R.Form p} (hx : x ∈ Component R p d m)
    (ne : x ≠ 0) : d ≤ m ∧ (d = 0 → m = 0) := by
  obtain ⟨_, _, e, h'⟩ := positive_component h p hx ne
  obtain ⟨rfl, rfl⟩ := bidegree_inj.mp e
  exact h'

theorem component_zero (h : R.Positive) {x : R.Form p} (hx : x ∈ Component R p 0 m) :
    ∃ c : ℂ, x = c • 1 := by
  refine positive_word h hx (P := fun i y => totalDegree i = 0 → ∃ c : ℂ, y = c • 1)
    (fun c _ => ⟨c, rfl⟩) (fun _ _ => ⟨0, (zero_smul ..).symm⟩) ?_ ?_ (δ_bidegree .. |>.trans (by simp))
  · intro i y z ih ih' he
    obtain ⟨a, rfl⟩ := ih he
    obtain ⟨b, rfl⟩ := ih' he
    exact ⟨a+b, (add_smul ..).symm⟩
  · intro i y hy z _ n _ _ _ he
    obtain ⟨a, b, rfl, _⟩ := positive_component h p hy z
    rw [bidegree_add, δ_bidegree] at he; omega

theorem component_induction (h : R.Positive) {x : R.Form p} (hx : x ∈ Component R p (d+1) m)
    {P : R.Form p → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (next : ∀ a b, 0 < b → a+b = m → ∀ y ∈ Component R p d a, y ≠ 0 →
      ∀ f ∈ weightSpace R b, P (y * R.tau p f)) : P x := by
  refine positive_word h hx (P := fun i y => i = bidegree (d+1) m → P y)
    ?_ (fun _ _ => zero) (fun _ _ _ hy hz e => add _ _ (hy e) (hz e)) ?_ rfl
  · intro _ e
    rw [← bidegree_zero, bidegree_inj] at e
    omega
  · intro i y hy z _ b hb f hf e
    obtain ⟨d', a, rfl, _⟩ := positive_component h p hy z
    rw [bidegree_add, bidegree_inj] at e
    obtain rfl := Nat.succ.inj e.1
    exact next _ _ hb e.2 y hy z f hf

theorem component_one (h : R.Positive) {x : R.Form p} (hx : x ∈ Component R p 1 m) :
    ∃ f ∈ weightSpace R m, R.tau p f = x := by
  refine component_induction (d := 0) h hx (P := fun y => ∃ f ∈ weightSpace R m, R.tau p f = y)
    ⟨0, Submodule.zero_mem _, map_zero _⟩ ?_ ?_
  · rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f+g, Submodule.add_mem _ hf hg, map_add ..⟩
  · intro a b _ e y hy z f hf
    obtain rfl := (component_support h hy z).2 rfl
    rw [zero_add] at e; subst b
    obtain ⟨c, rfl⟩ := component_zero h hy
    exact ⟨c • f, Submodule.smul_mem _ _ hf, by rw [map_smul, smul_mul_assoc, one_mul]⟩

theorem component_two (h : R.Positive) {x : R.Form p} (hx : x ∈ Component R p 2 m)
    {P : R.Form p → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (pair : ∀ a b, 0 < a → 0 < b → a+b = m → ∀ f ∈ weightSpace R a,
      ∀ g ∈ weightSpace R b, P (R.tau p f * R.tau p g)) : P x := by
  refine component_induction (d := 1) h hx zero add ?_
  intro a b hb e y hy z g hg
  obtain ⟨f, hf, rfl⟩ := component_one h hy
  exact pair a b (component_support h hy z).1 hb e f hf g hg

/-- Paired letters from an opposite tensor. -/
def tauSq (R : DilationGroup N) (p : Prop) : R.O ⊗[ℂ] R.O →ₗ[ℂ] R.Form p :=
  TensorProduct.lift ((LinearMap.mul ℂ _).compl₁₂ (R.tau p) (R.tau p))

theorem tauSq_tmul (p : Prop) (f g : R.O) :
    tauSq R p (f ⊗ₜ[ℂ] g) = R.tau p f * R.tau p g := rfl

theorem tau_removeConstant (p : Prop) (f : R.O) :
    R.tau p (removeConstant R.O f) = R.tau p f := by simp [removeConstant_def]

theorem tauSq_removeConstant (p : Prop) (t : R.O ⊗[ℂ] R.O) :
    tauSq R p (TensorProduct.map (removeConstant _) (removeConstant _) t) = tauSq R p t := by
  induction t with
  | tmul => simp [tauSq_tmul,tau_removeConstant]
  | add => simp [*]

theorem differential (p : Prop) (f : R.O) :
    (R.form p).d (R.tau p f) = tauSq R p (reducedCoproduct R f) := by
  obtain ⟨_, _, _, _, h⟩ := R.regular.coproductExpansion f
  rw [R.d_tau p h, reducedCoproduct, LinearMap.comp_apply, tauSq_removeConstant,
      (h.right_orbitExpansion R.regular).coact, map_sum]
  simp only [tauSq_tmul]

theorem d_tau_one (h : R.Positive) (p : Prop) {f : R.O} (hf : f ∈ weightSpace R 1) :
    (R.form p).d (R.tau p f) = 0 := by rw [differential,reducedCoproduct_one h hf,map_zero]

theorem leibniz_tau (f : R.O) (x : R.Form p) :
    (R.form p).d (R.tau p f * x) =
      (R.form p).d (R.tau p f) * x - R.tau p f * (R.form p).d x := by
  have : flipSign (R.form p).toGrading (R.tau p f) = _ := R.tau_flip p f
  rw [d_mul, this, neg_mul, sub_eq_add_neg]

end

end OAI.RepresentationTheory.CurrentAlgebra

/-! Tangents, their weight support, their invariant differential operators and ordinary Lie
bracket. -/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2

open OAI.Algebra.BigradedComplex Graded

variable {N K : Type} [Group N] [Group K] {R : DilationGroup N} {S : DilationGroup K}

/-- Tangent space at the identity. -/
def tangentSpace (R : DilationGroup N) : Submodule ℂ (Dual ℂ R.O) :=
  (R.generatorRelations True).dualAnnihilator

abbrev Tangent (R : DilationGroup N) := ↥(tangentSpace R)

theorem mem_tangentSpace (X : Dual ℂ R.O) : X ∈ tangentSpace R ↔ R.Normalized True X := by
  rw [tangentSpace, Submodule.mem_dualAnnihilator, R.normalized_iff]; rfl

theorem tangentCondition_tangent (X : Tangent R) : R.Normalized True X.val :=
  (mem_tangentSpace _).mp X.property

theorem tangent_ext {X Y : Tangent R} (e : ∀ f, X.val f = Y.val f) : X = Y :=
  Subtype.ext (LinearMap.ext e)

theorem tangent_one (X : Tangent R) : X.val 1 = 0 :=
  (tangentCondition_tangent X).one

theorem tangent_mul (X : Tangent R) (f g : R.O) :
    X.val (f*g) = ev 1 f * X.val g + ev 1 g * X.val f :=
  (tangentCondition_tangent X).mul trivial f g

/-- Weight support. -/
def HasWeight (X : Tangent R) (n : ℕ) : Prop :=
  ∀ ⦃i f⦄, f ∈ R.levels.component i → i ≠ loopDegree n → X.val f = 0

variable {X Y : Tangent R} {n m : ℕ}

theorem loop_nat_inj : loopDegree n = loopDegree m ↔ n = m := by
  simpa only [bidegree_loop, true_and] using (bidegree_inj (d := 0) (e := 0) (m := n) (n := m))

theorem HasWeight.weight (h : HasWeight X n) {f : R.O} (hf : f ∈ weightSpace R m) (ne : m ≠ n) :
    X.val f = 0 :=
  h hf (fun e => ne (loop_nat_inj.mp e))

theorem HasWeight.ext (h : HasWeight X n) (k : HasWeight Y n) (eq : ∀ f ∈ weightSpace R n,
      X.val f = Y.val f) :
    X = Y :=
  tangent_ext (fun f => by
    induction f using R.induction with
    | add => simp [*]
    | loop m f hf =>
      by_cases e : m = n
      · subst m; exact eq f hf
      · rw [h.weight hf e, k.weight hf e])

def pushforward {p : N →* K} (h : R.DilationMap S p) : Tangent R →ₗ[ℂ] Tangent S where
  toFun X := ⟨X.val ∘ₗ h.reg.pull.toLinearMap, (mem_tangentSpace _).mpr
    ((tangentCondition_tangent X).pre h.reg id)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pushforward_val {p : N →* K} (h : R.DilationMap S p) (X : Tangent R) (f : S.O) :
    (pushforward h X).val f = X.val (h.reg.pull f) := rfl

theorem HasWeight.pushforward {p : N →* K} (hX : HasWeight X n) (h : R.DilationMap S p) :
    HasWeight (pushforward h X) n :=
  fun _ _ hf => hX (h.pull hf)

def leftTrans (R : DilationGroup N) (x : N) : R.O →ₐ[ℂ] R.O :=
  (R.regular.reg_mul.comp ((IsRegular.const x).pair IsRegular.id)).pull

def rightTrans (R : DilationGroup N) (x : N) : R.O →ₐ[ℂ] R.O :=
  (R.regular.reg_mul.comp (IsRegular.id.pair (IsRegular.const x))).pull

theorem ev_leftTrans (f : R.O) (x y : N) :
    ev y (leftTrans R x f) = ev (x*y) f := rfl

theorem ev_rightTrans (f : R.O) (x y : N) :
    ev y (rightTrans R x f) = ev (y*x) f := rfl

/-- Left multiplication by infinitesimal element. -/
def dL (X : Tangent R) : R.O →ₗ[ℂ] R.O :=
  contractRight X.val ∘ₗ R.regular.right.coact

/-- Right multiplication by infinitesimal element. -/
def dR (X : Tangent R) : R.O →ₗ[ℂ] R.O :=
  contractLeft X.val ∘ₗ R.regular.right.coact

variable {ι : Type} [Fintype ι] {c d : ι → R.O} {f : R.O}

theorem cop_right (h : CoproductExpansion f c d) (x : N) :
    rightTrans R x f = ∑ i, ev x (c i) • d i :=
  (h.right_orbitExpansion R.regular) x

theorem cop_left (h : CoproductExpansion f c d) (x : N) :
    leftTrans R x f = ∑ i, ev x (d i) • c i :=
  ev_ext (fun y => by simpa [ev_leftTrans, mul_comm] using h y x)

theorem dL_on (X : Tangent R) (h : CoproductExpansion f c d) :
    dL X f = ∑ i, X.val (d i) • c i := by
  simp [dL, (h.right_orbitExpansion R.regular).coact]

theorem dR_on (X : Tangent R) (h : CoproductExpansion f c d) :
    dR X f = ∑ i, X.val (c i) • d i := by
  simp [dR, (h.right_orbitExpansion R.regular).coact]

theorem ev_dL (X : Tangent R) (f : R.O) (y : N) :
    ev y (dL X f) = X.val (rightTrans R y f) := by
  obtain ⟨_, _, _, _, h⟩ := R.regular.coproductExpansion f
  simp [dL_on X h, cop_right h, mul_comm]

theorem ev_dR (X : Tangent R) (f : R.O) (y : N) :
    ev y (dR X f) = X.val (leftTrans R y f) := by
  obtain ⟨_, _, _, _, h⟩ := R.regular.coproductExpansion f
  simp [dR_on X h, cop_left h, mul_comm]

theorem dL_mul (X : Tangent R) (f g : R.O) :
    dL X (f*g) = f * dL X g + g * dL X f :=
  ev_ext fun x => by simp [ev_dL,tangent_mul,ev_rightTrans]

theorem dR_mul (X : Tangent R) (f g : R.O) :
    dR X (f*g) = f * dR X g + g * dR X f :=
  ev_ext fun x => by simp [ev_dR,tangent_mul,ev_leftTrans]

theorem dL_right (X : Tangent R) (f : R.O) (x : N) :
    dL X (rightTrans R x f) = rightTrans R x (dL X f) :=
  ev_ext fun y => by
    rw [ev_dL, ev_rightTrans, ev_dL]
    exact congrArg _ (ev_ext fun _ => by simp [ev_rightTrans, mul_assoc])

theorem dR_left (X : Tangent R) (f : R.O) (x : N) :
    dR X (leftTrans R x f) = leftTrans R x (dR X f) :=
  ev_ext fun y => by
    rw [ev_dR, ev_leftTrans, ev_dR]
    exact congrArg _ (ev_ext fun _ => by simp [ev_leftTrans, mul_assoc])

theorem cop_dL (X : Tangent R) (h : CoproductExpansion f c d) :
    CoproductExpansion (dL X f) c (fun i => dL X (d i)) :=
  fun x y => by
    rw [← ev_rightTrans, ← dL_right, cop_right h]
    simp

theorem cop_dR (X : Tangent R) (h : CoproductExpansion f c d) :
    CoproductExpansion (dR X f) (fun i => dR X (c i)) d :=
  fun x y => by
    rw [← ev_leftTrans, ← dR_left, cop_left h]
    simp [mul_comm]

theorem HasWeight.left (h : HasWeight X n) : Shift R.levels R.levels (-loopDegree n) (dL X) := by
  intro i f hf
  by_cases z : f = 0
  · simp [z]
  obtain ⟨m, rfl⟩ := R.within hf z
  obtain ⟨_, _, _, _, hc, deg⟩ := R.cop hf
  rw [dL_on _ hc]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨a, b, rfl, ha, hb, _⟩ := deg i
  by_cases e : b = n
  · subst b; rw [Nat.cast_add, loop_add, add_neg_cancel_right]
    exact Submodule.smul_mem _ _ ha
  · rw [h.weight hb e, zero_smul]; exact Submodule.zero_mem _

theorem HasWeight.right (h : HasWeight X n) : Shift R.levels R.levels (-loopDegree n) (dR X) := by
  intro i f hf
  by_cases z : f = 0
  · simp [z]
  obtain ⟨m, rfl⟩ := R.within hf z
  obtain ⟨_, _, _, _, hc, deg⟩ := R.cop hf
  rw [dR_on _ hc]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨a, b, rfl, ha, hb, _⟩ := deg i
  by_cases e : a = n
  · subst a; rw [add_comm n b, Nat.cast_add, loop_add, add_neg_cancel_right]
    exact Submodule.smul_mem _ _ hb
  · rw [h.weight ha e, zero_smul]; exact Submodule.zero_mem _

def adjointDiff (X : Tangent R) : R.O →ₗ[ℂ] R.O :=
  dL X - dR X

theorem HasWeight.adjointDiff_shift (h : HasWeight X n) :
    Shift R.levels R.levels (-loopDegree n) (adjointDiff X) :=
  fun _ _ hf => Submodule.sub_mem _ (h.left hf) (h.right hf)

theorem unit_dL (X : Tangent R) (f : R.O) : ev 1 (dL X f) = X.val f := by
  rw [ev_dL]
  exact congrArg _ (ev_ext fun _ => by simp [ev_rightTrans])

theorem unit_dR (X : Tangent R) (f : R.O) : ev 1 (dR X f) = X.val f := by
  rw [ev_dR]
  exact congrArg _ (ev_ext fun _ => by simp [ev_leftTrans])

theorem unit_adjointDiff (X : Tangent R) (f : R.O) : ev 1 (adjointDiff X f) = 0 := by
  simp [adjointDiff, unit_dL, unit_dR]

theorem adjointDiff_mul (X : Tangent R) (f g : R.O) :
    adjointDiff X (f*g) = f * adjointDiff X g + g * adjointDiff X f := by
  simp only [adjointDiff, LinearMap.sub_apply, dL_mul, dR_mul]
  ring

private def tangentAdjoint (X : Tangent R) : Tangent R →ₗ[ℂ] Tangent R where
  toFun Y := ⟨Y.val ∘ₗ adjointDiff X, (mem_tangentSpace _).mpr
    { one := by
        have : adjointDiff X 1 = 0 := by simpa using (adjointDiff_mul X 1 1)
        simp [this]
      mul := by simp [adjointDiff_mul,tangent_mul,unit_adjointDiff] }⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem tangentAdjoint_on (X Y : Tangent R) (h : CoproductExpansion f c d) :
    (tangentAdjoint X Y).val f =
      ∑ i, (X.val (d i) * Y.val (c i) - X.val (c i) * Y.val (d i)) := by
  simp [tangentAdjoint, adjointDiff, dL_on _ h, dR_on _ h, Finset.sum_sub_distrib]

private theorem tangentAdjoint_comm (X Y : Tangent R) : tangentAdjoint X Y = - tangentAdjoint Y X :=
  tangent_ext fun f => by
    obtain ⟨_, _, _, _, h⟩ := R.regular.coproductExpansion f
    change (tangentAdjoint X Y).val f = -(tangentAdjoint Y X).val f
    simp only [tangentAdjoint_on _ _ h]
    simp [Finset.sum_sub_distrib, mul_comm]

def tangentBracket : Tangent R →ₗ[ℂ] Tangent R →ₗ[ℂ] Tangent R where
  toFun := tangentAdjoint
  map_add' X Y := LinearMap.ext fun Z => by
    rw [LinearMap.add_apply, tangentAdjoint_comm (X+Y) Z, map_add,
      tangentAdjoint_comm X Z, tangentAdjoint_comm Y Z, neg_add]
  map_smul' c X := LinearMap.ext fun Z => by
    rw [LinearMap.smul_apply, tangentAdjoint_comm (c • X) Z, map_smul,
      tangentAdjoint_comm X Z, smul_neg]; rfl

theorem tangentBracket_on (X Y : Tangent R) (h : CoproductExpansion f c d) :
    (tangentBracket X Y).val f =
      ∑ i, (X.val (d i) * Y.val (c i) - X.val (c i) * Y.val (d i)) :=
  tangentAdjoint_on X Y h

theorem tangentBracket_val (X Y : Tangent R) (f : R.O) :
    (tangentBracket X Y).val f = Y.val (adjointDiff X f) := rfl

theorem pushforward_tangentBracket {p : N →* K} (h : R.DilationMap S p) (X Y : Tangent R) :
    pushforward h (tangentBracket X Y) = tangentBracket (pushforward h X) (pushforward h Y) :=
  tangent_ext fun f => by
    obtain ⟨_, _, _, _, c⟩ := S.regular.coproductExpansion f
    rw [pushforward_val, tangentBracket_on _ _ c, tangentBracket_on _ _ (c.pull p h.reg)]
    rfl

theorem HasWeight.tangentBracket (h : HasWeight X n) (k : HasWeight Y m) :
    HasWeight (tangentBracket X Y) (n+m) := by
  intro i f hf hn
  refine k (h.adjointDiff_shift hf) (fun e => hn ?_)
  rw [add_comm n m, Nat.cast_add, loop_add, ← e]; abel

end

end OAI.RepresentationTheory.CurrentAlgebra

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

variable {A U V : Type} [Ring A] [_root_.Algebra ℂ A]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {L : Grading ℂ U} {M : Grading ℂ V}

def euler (L : Grading ℂ U) : U →ₗ[ℂ] U :=
  L.sumMaps fun i => ((i.2 : ℂ) / 2) • LinearMap.id

theorem euler_on {i : Degree} {x : U} (hx : x ∈ L.component i) :
    euler L x = ((i.2 : ℂ) / 2) • x :=
  L.sumMaps_apply hx _

theorem graded_euler : Graded.PreservesDegree L L (euler L) :=
  fun _ _ hx => by rw [euler_on hx]; exact Submodule.smul_mem _ _ hx

theorem euler_shift {k : Degree} {f : U →ₗ[ℂ] V}
    (h : Shift L M k f) (x : U) :
    euler M (f x) = f (euler L x) + ((k.2 : ℂ) / 2) • f x := by
  induction x using L.induction with
  | A => simp only [map_add, *,smul_add]; abel
  | H _ _ hx =>
    rw [euler_on (h hx), euler_on hx, map_smul, Prod.snd_add,
      Int.cast_add, add_div, add_smul]

theorem euler_graded {f : U →ₗ[ℂ] V}
    (h : Graded.PreservesDegree L M f) (x : U) : euler M (f x) = f (euler L x) := by
  induction x using L.induction with
  | A => simp [*]
  | H _ _ hx => rw [euler_on (h hx),euler_on hx,map_smul]

theorem euler_mul (G : AlgebraGrading A) (x y : A) :
    euler G.toGrading (x*y) = euler G.toGrading x * y + x * euler G.toGrading y := by
  induction x using G.toGrading.induction with
  | A => simp only [add_mul,map_add, *]; abel
  | H _ _ hx =>
    induction y using G.toGrading.induction with
    | A => simp only [mul_add,map_add, *]; abel
    | H _ _ hy =>
      rw [euler_on (G.mul hx hy), euler_on hx, euler_on hy, Prod.snd_add, Int.cast_add,
        add_div, add_smul, smul_mul_assoc, mul_smul_comm]

theorem euler_one (G : AlgebraGrading A) : euler G.toGrading 1 = 0 := by
  rw [euler_on G.unit]
  simp

variable {N : Type} [Group N] {R : DilationGroup N}

theorem euler_weight {n : ℕ} {f : R.O} (hf : f ∈ weightSpace R n) :
    euler R.levels f = (n : ℂ) • f := by
  rw [euler_on hf, loop_Q]
  push_cast
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]

theorem euler_unit (f : R.O) : ev 1 (euler R.levels f) = 0 := by
  induction f using R.induction with
  | add => simp [*]
  | loop n f hf =>
    rw [euler_weight hf]
    by_cases e : n = 0
    · simp [e]
    · simp [unit_weight R e hf]

def antipode (R : DilationGroup N) : R.O →ₐ[ℂ] R.O := R.regular.reg_inv.pull

theorem ev_antipode (f : R.O) (x : N) : ev x (antipode R f) = ev x⁻¹ f := rfl

theorem graded_antipode : Graded.PreservesDegree R.levels R.levels (antipode R).toLinearMap :=
  graded_iff.mpr fun z f => ev_ext fun x => by simp [ev_antipode]

theorem tangent_antipode (X : Tangent R) (f : R.O) :
    X.val (antipode R f) = -X.val f := by
  obtain ⟨ι, _, c, d, h⟩ := R.regular.coproductExpansion f
  have e : ∑ i, antipode R (c i) * d i = ev 1 f • 1 := ev_ext fun x => by
    simpa [ev_antipode] using (h x⁻¹ x).symm
  have t := congrArg X.val e
  simp only [map_sum, tangent_mul, ev_antipode, inv_one, Finset.sum_add_distrib,
    map_smul, tangent_one, smul_zero] at t
  suffices X.val f + X.val (antipode R f) = 0 by linear_combination this
  conv =>
    lhs
    left
    rw [← h.counit_l]
  conv =>
    lhs
    right
    rw [← h.counit_r]
  simp only [map_sum, map_smul, smul_eq_mul]; exact t

theorem dL_antipode (X : Tangent R) (f : R.O) :
    dL X (antipode R f) = -antipode R (dR X f) :=
  ev_ext fun x => by
    rw [ev_dL, map_neg, ev_antipode, ev_dR, ← tangent_antipode]
    exact congrArg _ (ev_ext fun y => by simp [ev_leftTrans, ev_rightTrans, ev_antipode])

def logarithmicDerivative (R : DilationGroup N) : R.O →ₗ[ℂ] R.O :=
  TensorProduct.lift ((LinearMap.mul ℂ _).compl₁₂ (antipode R).toLinearMap (euler R.levels))
    ∘ₗ R.regular.right.coact

variable {ι : Type} [Fintype ι] {c d : ι → R.O} {f : R.O}

theorem logDerivR_on (h : CoproductExpansion f c d) :
    logarithmicDerivative R f = ∑ i, antipode R (c i) * euler R.levels (d i) := by
  simp [logarithmicDerivative, (h.right_orbitExpansion R.regular).coact]

theorem graded_logDerivR : Graded.PreservesDegree R.levels R.levels (logarithmicDerivative R) := by
  intro i f hf
  by_cases z : f = 0
  · simp [z]
  obtain ⟨n, rfl⟩ := R.within hf z
  obtain ⟨_, _, _, _, h, deg⟩ := R.cop hf
  rw [logDerivR_on h]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨a, b, e, ha, hb, _⟩ := deg j
  rw [e, Nat.cast_add, loop_add]
  exact R.gra.mul (graded_antipode ha) (graded_euler hb)

theorem ev_logDerivR (f : R.O) (x : N) :
    ev x (logarithmicDerivative R f) = ev x (euler R.levels (rightTrans R x⁻¹ f)) := by
  obtain ⟨_, _, _, _, h⟩ := R.regular.coproductExpansion f
  simp [logDerivR_on h, ev_antipode, cop_right h]

theorem tangentCondition_logDerivR : R.Normalized True (logarithmicDerivative R) where
  one := ev_ext fun x => by rw [ev_logDerivR,map_one,euler_one R.gra]
  mul _ f g := ev_ext fun x => by
    rw [ev_logDerivR, map_mul, euler_mul R.gra]
    simp [ev_logDerivR, ev_rightTrans, mul_comm, add_comm]

def logDerivL (R : DilationGroup N) : R.O →ₗ[ℂ] R.O :=
  -(antipode R).toLinearMap ∘ₗ logarithmicDerivative R

theorem tangentCondition_logDerivL : R.Normalized True (logDerivL R) :=
  tangentCondition_logDerivR.post (-(antipode R).toLinearMap)

theorem graded_logDerivL : Graded.PreservesDegree R.levels R.levels (logDerivL R) :=
  fun _ _ hf => Submodule.neg_mem _ (graded_antipode (graded_logDerivR hf))

theorem ev_logDerivL (f : R.O) (x : N) :
    ev x (logDerivL R f) = ev x (euler R.levels (leftTrans R x⁻¹ f)) := by
  obtain ⟨_, _, c, d, h⟩ := R.regular.coproductExpansion f
  have sc : ∑ i, c i * antipode R (d i) = ev 1 f • 1 :=
    ev_ext fun y => by simpa [ev_antipode] using (h y y⁻¹).symm

  have ea (d : R.O) : euler R.levels (antipode R d) = antipode R (euler R.levels d) :=
    euler_graded graded_antipode d
  have t := congrArg (ev x) (congrArg (euler R.levels) sc)
  simp only [map_sum, euler_mul R.gra, ea, map_smul, euler_one R.gra, smul_zero, map_zero,
    map_add, map_mul, ev_antipode, Finset.sum_add_distrib] at t
  change ev x (-antipode R (logarithmicDerivative R f)) = _
  rw [map_neg, ev_antipode, ev_logDerivR, inv_inv, cop_right h, cop_left h]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp only [mul_comm] at t ⊢
  linear_combination -t

theorem logDerivL_contract (h : CoproductExpansion f c d) :
    ∑ i, logDerivL R (c i) * d i = euler R.levels f :=
  ev_ext fun x => by
    have cancel : leftTrans R x⁻¹ (leftTrans R x f) = f :=
      ev_ext fun _ => by simp [ev_leftTrans]
    have e : ev x (logDerivL R (leftTrans R x f)) = ev x (euler R.levels f) := by
      rw [ev_logDerivL, cancel]
    rw [← e, cop_left h]
    simp [mul_comm]

theorem tau_logDeriv (f : R.O) :
    R.tau True (logarithmicDerivative R f) = R.tau True (euler R.levels f) := by
  obtain ⟨_, _, c, d, h⟩ := R.regular.coproductExpansion f
  rw [logDerivR_on h]
  conv_rhs => rw [← h.counit_l]
  simp [DilationGroup.tau_mul, ev_antipode, euler_unit]

private theorem contract_dL (X : Tangent R) (h : CoproductExpansion f c d) :
    ∑ i, antipode R (c i) * dL X (d i) = X.val f • 1 :=
  ev_ext fun x => by
    have e : ev x (dL X (rightTrans R x⁻¹ f)) = X.val f := by
      rw [dL_right, ev_rightTrans, mul_inv_cancel, unit_dL]
    simp [ev_antipode, ← e, cop_right h]

theorem dL_logDeriv {X : Tangent R} (hX : HasWeight X 1) (f : R.O) :
    dL X (logarithmicDerivative R f) = logarithmicDerivative R (adjointDiff X f) + X.val f • 1 := by
  have e (g : R.O) :
      dL X (euler R.levels g) = euler R.levels (dL X g) + dL X g := by
    rw [euler_shift hX.left]
    norm_num
  obtain ⟨_, _, c, d, h⟩ := R.regular.coproductExpansion f
  rw [adjointDiff, LinearMap.sub_apply, map_sub, logDerivR_on h, logDerivR_on (cop_dL X h),
    logDerivR_on (cop_dR X h), ← contract_dL X h]
  simp only [map_sum, dL_mul, dL_antipode, e, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

end OAI.RepresentationTheory.CurrentAlgebra
