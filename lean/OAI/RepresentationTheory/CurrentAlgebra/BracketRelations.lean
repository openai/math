import OAI.RepresentationTheory.CurrentAlgebra.LogarithmicDerivative

/-!
Relations among iterated tangent Lie brackets and the coordinate ring they determine.
-/

/-! Weight-one generating systems of tangent vectors. -/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

theorem proj_in {U : Type} [AddCommGroup U] [Module ℂ U] (L : Grading ℂ U) (i : Degree) (x : U) :
    L.proj i x ∈ L.component i := L.mem_component.mpr (L.proj_idempotent i x)

theorem shift_proj {U Z : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Z] [Module ℂ Z] {L : Grading ℂ U} {M : Grading ℂ Z}
    {k : Degree} {f : U →ₗ[ℂ] Z} (h : Shift L M k f) (i : Degree) (x : U) :
    f (L.proj i x) = M.proj (i+k) (f x) := by
  simpa only [shiftGrading, add_sub_cancel_right] using (shift_shiftGrading.mp h).proj (i+k) x

variable {N K : Type} [Group N] [Group K] {R : DilationGroup N} {S : DilationGroup K} {m : ℕ}
  {f : R.O}

theorem eq_zero_of_projections_eq_zero (h : ∀ n : ℕ, R.levels.proj (loopDegree n) f = 0) :
    f = 0 := by
  refine R.dilation.weightProj_ext (fun w => ?_)
  rw [← R.proj_loop, map_zero]
  by_contra ne
  obtain ⟨n, e⟩ := R.within (proj_in R.levels (loopDegree w) f) ne
  rw [e, h] at ne; contradiction

/-- A chosen linear family of weight-one tangents. -/
structure Generators (R : DilationGroup N) where
  tangentMap : TracelessMatrix →ₗ[ℂ] Tangent R
  hasWeight (v : TracelessMatrix) : HasWeight (tangentMap v) 1

namespace Generators
variable (s : Generators R)

structure SeparatesPrimitives : Prop where
  positive : R.Positive
  test {m : ℕ} (hm : 0 < m) {f : R.O} (hf : f ∈ weightSpace R m) (hp : Primitive f)
    (e : ∀ v, (s.tangentMap v).val f = 0) : f = 0

def KilledByGenerators (f : R.O) : Prop := ∀ v, dL (s.tangentMap v) f = 0

variable {s}

theorem KilledByGenerators.piece (q : s.KilledByGenerators f) (i : Degree) :
    s.KilledByGenerators (R.levels.proj i f) :=
  fun v => by rw [shift_proj (s.hasWeight v).left,q v,map_zero]

theorem KilledByGenerators.tangent_zero (q : s.KilledByGenerators f) (v : TracelessMatrix) :
    (s.tangentMap v).val f = 0 := by rw [← unit_dL,q v,map_zero]

private theorem KilledByGenerators.slice (q : s.KilledByGenerators f) (x : N) :
    s.KilledByGenerators (evalTensor x (reducedCoproduct R f)) := by
  intro v
  have e : evalTensor x (reducedCoproduct R f) =
      rightTrans R x f - f + (ev 1 f - ev x f) • 1 :=
    ev_ext fun _ => by simp [ev_reducedCoproduct,ev_rightTrans]; ring
  rw [e, map_add, map_sub, dL_right, q v, map_zero, map_smul]
  have one : dL (s.tangentMap v) 1 = 0 := ev_ext fun _ => by simp [ev_dL,tangent_one]
  rw [one, smul_zero, add_zero, sub_self]

/-- A positive-weight homogeneous function with all chosen left directional derivatives zero is
zero. -/
theorem SeparatesPrimitives.eq_zero_of_killedByGenerators (h : s.SeparatesPrimitives) (hm : 0 < m)
    (hf : f ∈ weightSpace R m)
    (q : s.KilledByGenerators f) : f = 0 := by
  induction m using Nat.strong_induction_on generalizing f with
  | _ m ih =>
    refine h.test hm hf (primitive_iff.mpr ⟨unit_weight _ hm.ne' hf, evalTensor_ext fun x => ?_⟩)
      q.tangent_zero
    rw [map_zero]
    refine eq_zero_of_projections_eq_zero (fun n => ?_)
    by_cases range : 0 < n ∧ n < m
    · exact ih n range.2 range.1 (proj_in ..) ((q.slice x).piece _)
    refine on_reducedCoproduct h.positive hf
      (p := fun t => R.levels.proj (loopDegree n) (evalTensor x t) = 0) (by simp) ?_ ?_
    · intro _ _ ha hb; rw [map_add, map_add, ha, hb, add_zero]
    · intro a b ha hb e c _ d hd
      have ne : loopDegree n ≠ loopDegree b := by rw [Ne,loop_nat_inj]; omega
      rw [evalTensor_tmul, map_smul, R.levels.proj_eq_zero_of_ne ne hd, smul_zero]

end Generators

theorem minus_one (n : ℕ) :
    loopDegree (↑(n+1 : ℕ)) + -loopDegree (↑(1 : ℕ)) = loopDegree n := by
  rw [Nat.cast_add, loop_add, add_neg_cancel_right]

namespace Generators
variable (s : Generators R)

def iteratedTangentBracket : (n : ℕ) → (Fin (n+1) → TracelessMatrix) → Tangent R
| 0, t => s.tangentMap (t 0)
| n+1, t => tangentBracket (s.tangentMap (t 0)) (iteratedTangentBracket n (Fin.tail t))

theorem iteratedTangentBracket_weight (n : ℕ) (t : Fin (n+1) → TracelessMatrix) :
    HasWeight (s.iteratedTangentBracket n t) (n+1) := by
  induction n with
  | zero => exact s.hasWeight _
  | succ n ih =>
    rw [iteratedTangentBracket]; conv => enter [2]; rw [add_comm]
    exact (s.hasWeight _).tangentBracket (ih _)

variable {s}

theorem SeparatesPrimitives.logDeriv (h : s.SeparatesPrimitives) {n : ℕ}
    (hf : f ∈ weightSpace R (n+1))
    (e : ∀ t, (s.iteratedTangentBracket n t).val f = 0) :
    logarithmicDerivative R f = 0 := by
  induction n generalizing f with
  | zero =>
    have hp := primitive_one h.positive hf
    rw [h.test (Nat.succ_pos _) hf hp (fun v => e (fun _ => v)), map_zero]
  | succ n ih =>
    apply h.eq_zero_of_killedByGenerators (Nat.succ_pos _) (graded_logDerivR hf)
    intro v
    rw [dL_logDeriv (s.hasWeight v), (s.hasWeight v).weight hf (by omega), zero_smul, add_zero]
    refine ih ?_ (fun t => ?_)
    · have := (s.hasWeight v).adjointDiff_shift hf
      rw [minus_one] at this
      exact this
    · have := e (Fin.cons v t)
      rwa [iteratedTangentBracket, Fin.cons_zero, Fin.tail_cons, tangentBracket_val] at this

theorem SeparatesPrimitives.detect (h : s.SeparatesPrimitives) {n : ℕ}
    (hf : f ∈ weightSpace R (n+1))
    (e : ∀ t, (s.iteratedTangentBracket n t).val f = 0) :
    R.tau True f = 0 := by
  have := tau_logDeriv f
  rw [h.logDeriv hf e, map_zero, euler_weight hf, map_smul] at this
  exact (smul_eq_zero.mp this.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

variable (s) in
/-- Vector-valued functoriality. -/
def push {p : N →* K} (h : R.DilationMap S p) : Generators S where
  tangentMap := pushforward h ∘ₗ s.tangentMap
  hasWeight v := (s.hasWeight v).pushforward h

variable {p : N →* K}

theorem pushforward_iteratedTangentBracket {r : Generators S} (h : R.DilationMap S p)
    (ok : ∀ v, pushforward h (s.tangentMap v) = r.tangentMap v)
    (n : ℕ) (t : Fin (n+1) → TracelessMatrix) :
    pushforward h (s.iteratedTangentBracket n t) = r.iteratedTangentBracket n t := by
  induction n with
  | zero => exact ok _
  | succ n ih => rw [iteratedTangentBracket,iteratedTangentBracket,pushforward_tangentBracket,ih,ok]

end Generators

theorem pull_dL {p : N →* K} (h : R.DilationMap S p) (X : Tangent R) (g : S.O) :
    h.reg.pull (dL (pushforward h X) g) = dL X (h.reg.pull g) :=
  ev_ext fun x => by
    rw [ev_pull, ev_dL, ev_dL, pushforward_val]
    exact congrArg X.val (ev_ext fun _ => by simp [ev_rightTrans])

namespace Generators

theorem SeparatesPrimitives.dense {s : Generators S} (hs : s.SeparatesPrimitives) {p : N →* K}
    (h : R.DilationMap S p)
    (lift : ∀ v, ∃ X, pushforward h X = s.tangentMap v) : Function.Injective h.reg.pull := by
  rw [injective_iff_map_eq_zero]
  suffices ∀ n : ℕ, ∀ g ∈ weightSpace S n, h.reg.pull g = 0 → g = 0 by
    intro g e
    refine eq_zero_of_projections_eq_zero fun n => this n _ (proj_in ..) ?_
    have := OAI.RepresentationTheory.Graded.PreservesDegree.proj h.pull (loopDegree n) g
    simpa [e] using this

  intro n
  induction n with
  | zero =>
    intro g hg e
    have h0 : ev 1 g = 0 := by simpa using congrArg (ev 1) e
    rw [← S.positive_scalar hs.positive (f := g)
        (by simpa only [weightSpace, Nat.cast_zero, loop_zero] using hg),
      h0, zero_smul]
  | succ n ih =>
    intro g hg e
    refine hs.eq_zero_of_killedByGenerators (Nat.succ_pos n) hg (fun v => ih _ ?_ ?_)
    · have := (s.hasWeight v).left hg
      rw [minus_one] at this
      exact this
    · obtain ⟨X, hX⟩ := lift v
      rw [← hX, pull_dL, e, map_zero]

end Generators

end

end OAI.RepresentationTheory.CurrentAlgebra

/-! Bracket laws of a chosen tangent generating system. -/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

abbrev BracketRelations := (n : ℕ) → Set ((Fin (n+2) → TracelessMatrix) →₀ ℂ)

variable {N K : Type} [Group N] [Group K] {R : DilationGroup N} {S : DilationGroup K}

theorem HasWeight.proj {X : Tangent R} {n : ℕ} (h : HasWeight X n) (f : R.O) :
    X.val (R.levels.proj (loopDegree n) f) = X.val f := by
  induction f using R.levels.induction with
  | A => simp [*]
  | H i f hf =>
    by_cases e : i = loopDegree n
    · rw [← e, R.levels.mem_component.mp hf]
    rw [R.levels.proj_eq_zero_of_ne (Ne.symm e) hf, map_zero, h hf e]

namespace Generators
variable (s : Generators R)

def bracketSum (n : ℕ) : ((Fin (n+1) → TracelessMatrix) →₀ ℂ) →ₗ[ℂ] Tangent R :=
  Finsupp.linearCombination ℂ (s.iteratedTangentBracket n)

def relations : BracketRelations := fun n => { z | s.bracketSum (n+1) z = 0 }

theorem bracketSum_single (n : ℕ) (t : Fin (n+1) → TracelessMatrix) :
    s.bracketSum n (Finsupp.single t 1) = s.iteratedTangentBracket n t := by simp [bracketSum]

theorem pushforward_bracketSum {s : Generators R} {r : Generators S} {p : N →* K}
    (h : R.DilationMap S p)
    (ok : ∀ v, pushforward h (s.tangentMap v) = r.tangentMap v)
    (n : ℕ) (z : (Fin (n+1) → TracelessMatrix) →₀ ℂ) :
    pushforward h (s.bracketSum n z) = r.bracketSum n z := by
  simp [bracketSum, Finsupp.linearCombination_apply, Finsupp.sum,
      pushforward_iteratedTangentBracket h ok]

theorem relations_le {s : Generators R} {r : Generators S} {p : N →* K} (h : R.DilationMap S p)
    (ok : ∀ v, pushforward h (s.tangentMap v) = r.tangentMap v) : s.relations ≤ r.relations := by
  intro n z (hz : s.bracketSum (n+1) z = 0)
  show r.bracketSum _ z = 0
  rw [← pushforward_bracketSum h ok, hz, map_zero]

private theorem polynomial_iteratedTangentBracket (n : ℕ) :
    IsPolynomial ⊤ (s.iteratedTangentBracket n) := by
  have start (m : ℕ) : IsPolynomial ⊤ (fun t : Fin (m+1) → TracelessMatrix => s.tangentMap (t 0)) :=
    (poly_letter.map s.tangentMap).comp (fun _ _ => trivial)
  induction n with
  | zero => exact start 0
  | succ n ih =>
    exact (start (n+1)).bilinear
      (ih.comp (show IsRegular ⊤ ⊤ (@Fin.tail _ _) from fun _ _ => trivial)) tangentBracket

theorem bracketSum_finite (n : ℕ) : FiniteDimensional ℂ (s.bracketSum n).range := by
  rw [bracketSum, Finsupp.range_linearCombination]
  exact (s.polynomial_iteratedTangentBracket n).finite

private theorem onto {Z W : Type} [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    [AddCommGroup W] [Module ℂ W]
    (pair : Z →ₗ[ℂ] Dual ℂ W) (inj : Function.Injective pair) :
    Function.Surjective pair.flip := by
  rw [← LinearMap.dualMap_injective_iff]
  intro a b e
  obtain ⟨s, rfl⟩ := (evalEquiv ℂ Z).surjective a
  obtain ⟨t, rfl⟩ := (evalEquiv ℂ Z).surjective b
  exact congrArg _ (inj (LinearMap.ext (fun f => LinearMap.congr_fun e f)))

/-- Finite interpolation by coordinates. -/
theorem interpolate {W Z : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] (pair : Z →ₗ[ℂ] Dual ℂ W) (inj : Function.Injective pair)
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (x : U →ₗ[ℂ] Z) [FiniteDimensional ℂ x.range]
    (l : Dual ℂ U) (h : x.ker ≤ l.ker) :
    ∃ f : W, ∀ u, pair (x u) f = l u := by
  have surj := onto (pair ∘ₗ x.range.subtype) (inj.comp Subtype.val_injective)
  have h' : x.rangeRestrict.ker ≤ l.ker := by rwa [LinearMap.ker_rangeRestrict]
  obtain ⟨v, hv⟩ := factor_ker h'
  obtain ⟨f, rfl⟩ := surj v
  exact ⟨f, hv⟩

def testTangent (f : R.O) : Dual ℂ (Tangent R) :=
  (tangentSpace R).subtype.flip f

theorem hasWeight_range (n : ℕ) {X : Tangent R} (h : X ∈ (s.bracketSum n).range) :
    HasWeight X (n+1) := by
  intro i f hf hi
  suffices (s.bracketSum n).range ≤ (testTangent f).ker from this h
  rw [bracketSum, Finsupp.range_linearCombination]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t, rfl⟩
  exact s.iteratedTangentBracket_weight n t hf hi

/-- If r has more relations than s in a weight, any r-coordinate functional on bracket words
agrees with that of some homogeneous s-coordinate. -/
theorem lift_coeff_of_ker_le (r : Generators S) (n : ℕ) (le : (s.bracketSum n).ker ≤
      (r.bracketSum n).ker)
    (g : S.O) :
    ∃ f ∈ weightSpace R (n+1), ∀ t,
      (s.iteratedTangentBracket n t).val f = (r.iteratedTangentBracket n t).val g := by
  have := s.bracketSum_finite n
  obtain ⟨f, hf⟩ := interpolate (tangentSpace R).subtype Subtype.val_injective
    (s.bracketSum n) (testTangent g ∘ₗ r.bracketSum n) (fun z hz => by
      have : r.bracketSum n z = 0 := le hz
      simp [this])
  refine ⟨_, proj_in _ _ f, fun t => ?_⟩
  rw [(s.iteratedTangentBracket_weight n t).proj]
  have := hf (Finsupp.single t 1)
  rw [LinearMap.comp_apply, bracketSum_single, bracketSum_single] at this
  exact this

end Generators

end

end OAI.RepresentationTheory.CurrentAlgebra

/-! Coordinate model classification by laws. -/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

variable {N K : Type} [Group N] [Group K] {R : DilationGroup N} {S : DilationGroup K}

/-- Weight-one projection is an augmentation derivation. -/
theorem tangentCondition_first (h : R.Positive) :
    R.Normalized True (R.levels.proj (loopDegree 1)) where
  one := R.levels.proj_eq_zero_of_ne ((loop_nat_inj (n := 1) (m := 0)).not.mpr (by decide)) R.gra.unit
  mul _ f g := by
    induction f using R.induction with
    | add => simp only [add_mul,map_add, *,smul_add,add_smul]; abel
    | loop a f hf =>
      induction g using R.induction with
      | add => simp only [mul_add,map_add, *,smul_add,add_smul]; abel
      | loop b g hg =>
        have ne : loopDegree 1 ≠ 0 := (loop_nat_inj (n := 1) (m := 0)).not.mpr (by decide)
        by_cases z : a = 0
        · subst a
          change f ∈ R.levels.component 0 at hf
          rw [R.levels.proj_eq_zero_of_ne ne hf, smul_zero, add_zero]
          conv_lhs => rw [← R.positive_scalar h hf, smul_mul_assoc, one_mul, map_smul]
        by_cases z' : b = 0
        · subst b
          change g ∈ R.levels.component 0 at hg
          rw [R.levels.proj_eq_zero_of_ne ne hg, smul_zero, zero_add]
          conv_lhs => rw [← R.positive_scalar h hg, mul_smul_comm, mul_one, map_smul]
        rw [unit_weight R z hf, unit_weight R z' hg, zero_smul, zero_smul, add_zero]
        refine R.levels.proj_eq_zero_of_ne ?_ (R.gra.mul hf hg)
        rw [← loop_add, ← Nat.cast_add]
        exact (loop_nat_inj (n := 1)).not.mpr (by omega)

def firstTangent (h : R.Positive) (x : N) : Tangent R :=
  ⟨(ev x).toLinearMap ∘ₗ R.levels.proj (loopDegree 1),
    (mem_tangentSpace _).mpr ((tangentCondition_first h).post _)⟩

theorem hasWeight_firstTangent (h : R.Positive) (x : N) : HasWeight (firstTangent h x) 1 :=
  fun _ _ hf ne => by rw [Nat.cast_one] at ne; simp [firstTangent,R.levels.proj_eq_zero_of_ne ne.symm hf]

theorem firstTangent_weight (h : R.Positive) (x : N) {f : R.O} (hf : f ∈ weightSpace R 1) :
    (firstTangent h x).val f = ev x f := by
  change ev x (R.levels.proj _ f) = _
  exact congrArg _ (R.levels.mem_component.mp hf)

theorem pushforward_firstTangent {p : N →* K} (h : R.DilationMap S p) (hR : R.Positive)
    (hS : S.Positive) (x : N) :
    pushforward h (firstTangent hR x) = firstTangent hS (p x) :=
  ((hasWeight_firstTangent hR x).pushforward h).ext (hasWeight_firstTangent hS _) fun f hf => by
    rw [pushforward_val, firstTangent_weight hS _ hf]
    exact firstTangent_weight hR x (h.pull hf)

variable {O P : CoordinateRing FreeGroupOnNonzeroMatrices}
namespace EquivariantCoordinates
variable (g : EquivariantCoordinates O)

def generators : Generators g.dilationGroup where
  tangentMap := {
    toFun v := firstTangent g.positive (γ v)
    map_add' v w := tangent_ext fun f => by
      obtain ⟨l, hl⟩ := g.admissibleCoordinates.linear (proj_in g.dilationGroup.levels _ f)
      change ev (γ (v+w)) (g.dilationGroup.levels.proj (loopDegree 1) f) =
        ev (γ v) (g.dilationGroup.levels.proj (loopDegree 1) f) + ev (γ w) (g.dilationGroup.levels.proj (loopDegree 1) f)
      rw [Nat.cast_one] at hl
      rw [hl, hl, hl, sumGenerators_γ, sumGenerators_γ, sumGenerators_γ, map_add]
    map_smul' c v := tangent_ext fun f => by
      obtain ⟨l, hl⟩ := g.admissibleCoordinates.linear (proj_in g.dilationGroup.levels _ f)
      change ev (γ (c • v)) (g.dilationGroup.levels.proj (loopDegree 1) f) =
        c • ev (γ v) (g.dilationGroup.levels.proj (loopDegree 1) f)
      rw [Nat.cast_one] at hl
      rw [hl, hl, sumGenerators_γ, sumGenerators_γ, map_smul] }
  hasWeight _ := hasWeight_firstTangent g.positive _

theorem separatesPrimitives : g.generators.SeparatesPrimitives where
  positive := g.positive
  test {m} _ {f} hf hp e := by
    by_cases hm : m = 1
    · subst m
      refine ev_ext ?_
      intro x
      rw [map_zero, hp.ext (fun _ => 0) (by simp) ?_]
      intro v
      rw [← firstTangent_weight g.positive _ hf]; exact e v
    exact g.admissibleCoordinates.primitive_unique hm hf hp

abbrev incl (k : EquivariantCoordinates P) (h : P ≤ O) :
    g.dilationGroup.DilationMap k.dilationGroup (.id _) :=
  k.toGradedCoordinates.arrow g.toGradedCoordinates h

theorem pushforward_run (k : EquivariantCoordinates P) (h : P ≤ O) (v : TracelessMatrix) :
    pushforward (g.incl k h) (g.generators.tangentMap v) = k.generators.tangentMap v :=
  pushforward_firstTangent (g.incl k h) g.positive k.positive (γ v)

abbrev relations : BracketRelations := g.generators.relations

theorem relations_le (k : EquivariantCoordinates P) (h : P ≤ O) : g.relations ≤ k.relations :=
  Generators.relations_le _ (g.pushforward_run k h)

end EquivariantCoordinates

theorem logDeriv_pull {p : N →* K} (h : R.DilationMap S p) (f : S.O) :
    logarithmicDerivative R (h.reg.pull f) = h.reg.pull (logarithmicDerivative S f) := by
  obtain ⟨_, _, _, _, c⟩ := S.regular.coproductExpansion f
  rw [logDerivR_on c, logDerivR_on (c.pull p h.reg), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  exact congrArg₂ _ (ev_ext fun _ => by simp [ev_antipode]) (euler_graded h.pull _)

theorem generates_logDeriv (h : R.Positive) (B : Subalgebra ℂ R.O)
    (v : ∀ n : ℕ, ∀ f ∈ weightSpace R (n+1), logarithmicDerivative R f ∈ B)
    (f : R.O) : f ∈ B := by
  induction f using R.induction with
  | add => exact B.add_mem ‹_› ‹_›
  | loop m f hf =>
    induction m using Nat.strong_induction_on generalizing f with
    | _ m ih =>
      cases m with
      | zero =>
        rw [← R.positive_scalar h (f := f) hf]
        exact B.smul_mem B.one_mem _
      | succ m =>
        obtain ⟨_, _, c, d, hc, deg⟩ := R.cop hf
        have error : logarithmicDerivative R f - euler R.levels f ∈ B := by
          rw [logDerivR_on hc]
          conv =>
            enter [2, 2]
            rw [← hc.counit_l]
          rw [map_sum, ← Finset.sum_sub_distrib]
          refine Subalgebra.sum_mem _ fun i _ => ?_
          rw [map_smul]
          obtain ⟨a, b, e, ha, hb, _⟩ := deg i
          by_cases z : b = 0
          · subst b
            rw [euler_weight (n := 0) hb]
            simp
          by_cases z' : a = 0
          · subst a
            have : antipode R (c i) = ev 1 (c i) • 1 :=
              (congrArg (antipode R) (R.positive_scalar h ha).symm).trans (by rw [map_smul, map_one])
            rw [this, smul_mul_assoc, one_mul, sub_self]
            exact B.zero_mem
          rw [unit_weight R z' ha, zero_smul, sub_zero]
          exact B.mul_mem (ih a (by omega) _ (graded_antipode ha))
            (ih b (by omega) _ (graded_euler hb))
        have y := B.sub_mem (v m f hf) error
        rw [sub_sub_cancel, euler_weight (n := m+1) hf] at y
        have := B.smul_mem y (↑(m+1 : ℕ) : ℂ)⁻¹
        rwa [inv_smul_smul₀ (by exact_mod_cast Nat.succ_ne_zero m)] at this

namespace EquivariantCoordinates
variable (g : EquivariantCoordinates O) (k : EquivariantCoordinates P)

/-- Reverse inclusion. -/
theorem le_of_relations (le : g.relations ≤ k.relations) : P ≤ O := by
  suffices ∀ n :
      ℕ, ∀ f ∈ weightSpace k.dilationGroup (n+1), (logarithmicDerivative k.dilationGroup f).val ∈
        O from
    fun f hf => generates_logDeriv k.positive (O.comap P.val) this ⟨f, hf⟩
  intro n f hf
  cases n with
  | zero =>
    obtain ⟨l, hl⟩ := k.admissibleCoordinates.linear (graded_logDerivR hf)
    exact ((g.polynomial_sumGenerators.map l).congr (fun x => (hl x).symm)).coord
  | succ n =>
    obtain ⟨a, ha, e⟩ := g.generators.lift_coeff_of_ker_le k.generators (n+1) (le n) f
    let φ := g.free_arrow.reg.pull
    let ψ := k.free_arrow.reg.pull
    have z : logarithmicDerivative free (φ a - ψ f) = 0 := by
      refine equivariantCoordinates_free.separatesPrimitives.logDeriv (n := n+1)
        (Submodule.sub_mem _ (g.free_arrow.pull ha) (k.free_arrow.pull hf)) (fun t => ?_)
      rw [map_sub, sub_eq_zero]
      have ex := e t
      rw [← Generators.pushforward_iteratedTangentBracket g.free_arrow
          (equivariantCoordinates_free.pushforward_run g g.le_free),
        ← Generators.pushforward_iteratedTangentBracket k.free_arrow (equivariantCoordinates_free.pushforward_run k k.le_free)] at ex
      exact ex

    rw [map_sub, sub_eq_zero] at z
    have eq :
        φ (logarithmicDerivative g.dilationGroup a) = ψ (logarithmicDerivative k.dilationGroup f) :=
      ((logDeriv_pull g.free_arrow a).symm.trans z).trans (logDeriv_pull k.free_arrow f)
    change (ψ (logarithmicDerivative k.dilationGroup f)).val ∈ O
    rw [← eq]
    exact (logarithmicDerivative g.dilationGroup a).property

end EquivariantCoordinates

def tangentKernel (X : Tangent R) : Subalgebra ℂ R.O where
  carrier := X.val.ker
  add_mem' := X.val.ker.add_mem
  mul_mem' := by
    intro f g (hf : X.val f = 0) (hg : X.val g = 0)
    show X.val (f*g) = 0
    rw [tangent_mul, hf, hg, mul_zero, mul_zero, add_zero]
  algebraMap_mem' c := by
    show X.val _ = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, tangent_one, smul_zero]

def kernelCoordinates (X : Tangent R) : CoordinateRing N :=
  (tangentKernel X).map R.O.val

theorem tangentKernel_zero (X : Tangent R) (h : R.O ≤ kernelCoordinates X) : X = 0 :=
  tangent_ext (fun f => by
    obtain ⟨g, hg, e⟩ := h f.property
    rw [← show g = f from Subtype.ext e]
    exact hg)

theorem relations_additiveCoordinates (r : BracketRelations) :
    r ≤ equivariantCoordinates_additiveCoordinates.relations := by
  intro n z _
  let X := equivariantCoordinates_additiveCoordinates.generators.bracketSum (n+1) z
  have hue : HasWeight X (n+2) :=
    equivariantCoordinates_additiveCoordinates.generators.hasWeight_range _ ⟨z, rfl⟩
  show X = 0
  refine tangentKernel_zero X (pullCoords_le (IsRegular.adjoin ?_))
  rintro _ ⟨l, rfl⟩
  obtain ⟨v, rfl⟩ := traceForm_surjective l
  exact ⟨equivariantCoordinates_additiveCoordinates.linearCoordinate v,
      hue.weight (equivariantCoordinates_additiveCoordinates.linearCoordinate_weight v) (by omega),
      rfl⟩

def model (r : BracketRelations) : CoordinateRing FreeGroupOnNonzeroMatrices :=
  sSup { O | ∃ h : EquivariantCoordinates O, r ≤ h.relations }

theorem equivariantCoordinates_model (r : BracketRelations) : EquivariantCoordinates (model r) :=
  EquivariantCoordinates.sSup (fun _ h => h.choose) ⟨additiveCoordinates,
      equivariantCoordinates_additiveCoordinates, relations_additiveCoordinates r⟩

theorem EquivariantCoordinates.le_model (g : EquivariantCoordinates O) {r : BracketRelations}
    (h : r ≤ g.relations) :
    O ≤ model r := by
  unfold model
  apply le_sSup
  exact ⟨g, h⟩

theorem relations_model (r : BracketRelations) :
    r ≤ (equivariantCoordinates_model r).relations := by
  intro n z hz
  let X := (equivariantCoordinates_model r).generators.bracketSum (n+1) z
  refine tangentKernel_zero X (sSup_le ?_)
  rintro O ⟨g, h⟩ f hf
  have le := g.le_model h
  have zero : pushforward ((equivariantCoordinates_model r).incl g le) X = 0 :=
    (Generators.pushforward_bracketSum _ ((equivariantCoordinates_model r).pushforward_run g le) (n+1) z).trans (h n hz)
  refine ⟨⟨f, le hf⟩, ?_, rfl⟩
  change (pushforward ((equivariantCoordinates_model r).incl g le) X).val ⟨f, hf⟩ = 0
  rw [zero]; rfl

theorem EquivariantCoordinates.model_relations (g : EquivariantCoordinates O) :
    model g.relations = O :=
  le_antisymm (g.le_of_relations _ (relations_model _)) (g.le_model le_rfl)

def SaturatedRelations (r : BracketRelations) : Prop :=
  (equivariantCoordinates_model r).relations = r

theorem EquivariantCoordinates.saturatedRelations (g : EquivariantCoordinates O) :
    SaturatedRelations g.relations :=
  le_antisymm ((equivariantCoordinates_model _).relations_le g (g.le_model le_rfl))
    (relations_model _)

end

end OAI.RepresentationTheory.CurrentAlgebra
