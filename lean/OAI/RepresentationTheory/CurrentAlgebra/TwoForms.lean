import OAI.RepresentationTheory.CurrentAlgebra.DualModes

/-!
Low-weight two-forms on the positive current algebra are analyzed using highest-weight coefficients
and the trace pairing.
-/

/-! Second loop cohomology. -/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

private def testTrace (b : TracelessMatrix →ₗ[ℂ] Dual ℂ TracelessMatrix) : ℂ :=
  2 * b E F + 2 * b F E + b H H

private theorem skew_factor (b : TracelessMatrix →ₗ[ℂ] Dual ℂ TracelessMatrix)
    (ht : testTrace b = 0)
    (hn : ∀ g, b (adj g E) (adj g E) = 0) :
    ∃ l : Dual ℂ TracelessMatrix, b = bracket.compr₂ l := by
  have ee : b E E = 0 := by simpa using hn 1
  have ff : b F F = 0 := by simpa only [swapBasis_E] using hn swapBasis
  unfold testTrace at ht
  have splits : b H H = 0 ∧ b E F + b F E = 0 ∧
      b E H + b H E = 0 ∧ b F H + b H F = 0 := by
    have a := hn (lower 1)
    have d := hn (lower (-1))
    have c := hn (lower 2)
    simp only [lower_E, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      ee, ff, smul_eq_mul] at a d c

    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (ht+a+d)/3
    · linear_combination (ht-(a+d)/2)/3
    · linear_combination (c-6*a+2*d)/6
    · linear_combination (c-3*a-d)/6
  obtain ⟨hh, ef, eh, fh⟩ := splits
  let l := (b E F) • hStar + (b H E / 2) • eStar + (b F H / 2) • fStar
  have le : l E = b H E / 2 := by simp [l,hStar,eStar,fStar,E]
  have lf : l F = b F H / 2 := by simp [l,hStar,eStar,fStar,F]
  have lh : l H = b E F := by simp [l,hStar,eStar,fStar,H]
  refine ⟨l, basis_ext ?_ ?_ ?_⟩
  all_goals apply basis_ext
  all_goals simp only [LinearMap.compr₂_apply, bracket_self, bracket_EF, bracket_FE, bracket_HE, bracket_EH,
    bracket_HF, bracket_FH, ee, ff, hh, map_zero, map_neg, map_smul, le, lf, lh, smul_eq_mul]
  · linear_combination eh
  · linear_combination ef
  · ring
  · ring
  · linear_combination fh

variable {c : CurrentForms} {i j k m : ℕ}

private theorem two_cocycle_identity (cycle : cd currentGroup c = 0)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (x y z : TracelessMatrix) :
    evalTwo (i+j) k c (bracket x y) z =
      evalTwo i (j+k) c x (bracket y z) - evalTwo j (i+k) c y (bracket x z) := by
  have e := evalThree_cd hi hj hk c x y z
  rw [cycle, map_zero, evalTwo_swap k] at e
  exact (sub_eq_zero.mp e.symm).symm

private theorem trace_split (cycle : cd currentGroup c = 0)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    testTrace (evalTwo (i+j) k c) =
      testTrace (evalTwo i (j+k) c) + testTrace (evalTwo j (i+k) c) := by
  have a := two_cocycle_identity cycle hi hj hk E F H
  have b := two_cocycle_identity cycle hi hj hk F H E
  have d := two_cocycle_identity cycle hi hj hk H E F
  simp only [bracket_EF, bracket_FE, bracket_FH, bracket_HF, bracket_HE, bracket_EH, map_smul,
      map_neg,
    LinearMap.smul_apply, smul_eq_mul] at a b d
  unfold testTrace
  linear_combination a + b + d

private theorem trace_lead (cycle : cd currentGroup c = 0) (hk : 0 < k) :
    testTrace (evalTwo (i+1) k c) = (i+1 : ℂ) * testTrace (evalTwo 1 (i+k) c) := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [trace_split cycle (Nat.succ_pos _) (by decide : 0 < 1) hk,
      ih (by omega), ← add_assoc, Nat.cast_succ]
    ring

private theorem trace_zero_lead (cycle : cd currentGroup c = 0) (hj : 0 < j) :
    testTrace (evalTwo 1 j c) = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    have e : testTrace (evalTwo (j+1) 1 c) = -testTrace (evalTwo 1 (j+1) c) := by
      unfold testTrace
      simp only [evalTwo_swap (j+1) 1]
      ring
    rw [trace_lead cycle (Nat.succ_pos _)] at e
    have z : (↑(j+2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j+1)
    apply (mul_eq_zero.mp _).resolve_left z
    push_cast
    linear_combination e

private theorem highestCoeff_shift (cycle : cd currentGroup c = 0)
    (hj : 0 < j) (hk : 0 < k) :
    evalTwo 1 (j+k) c E E = evalTwo j (1+k) c E E := by
  have e := two_cocycle_identity cycle (Nat.succ_pos 0) hj hk E E H
  simp only [bracket_self, bracket_EH, map_zero, LinearMap.zero_apply, map_neg, map_smul,
    smul_eq_mul] at e
  linear_combination e / 2

private theorem highestCoeff_zero (cycle : cd currentGroup c = 0) (hj : 0 < j) (hne : j ≠ 2) :
    evalTwo 1 j c E E = 0 := by
  by_cases h : j = 1
  · subst j
    linear_combination (evalTwo_swap 1 1 c E E) / 2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
  have a := highestCoeff_shift cycle (j := 2) (k := 1+k) (by omega) (by omega)
  have b := highestCoeff_shift cycle (j := 1+(1+k)) (k := 1) (by omega) (by omega)
  rw [← add_assoc 2] at a
  rw [show 1+(1+k)+1 = 3+k by omega, evalTwo_swap (1+(1+k))] at b
  linear_combination (a+b)/2

private theorem from_lead (cycle : cd currentGroup c = 0) (hj : 0 < j)
    (lead : evalTwo 1 (i+j) c = 0) (x y : TracelessMatrix) :
    evalTwo (i+1) j c x y = 0 := by
  induction i generalizing j x y with
  | zero =>
    rw [zero_add] at lead
    rw [lead]; rfl
  | succ i ih =>
    induction x using on_bracket with
    | base a b =>
      rw [two_cocycle_identity cycle (Nat.succ_pos i) (by decide : 0 < 1) hj,
        ih (by omega) (by rwa [← add_assoc]), lead]
      exact sub_zero _
    | add => simp [*]

theorem cd_cd {N : Type} [Group N] (R : DilationGroup N) (x : CE R) : cd R (cd R x) = 0 := by
  exact (R.form True).d_sq _

theorem cycle_formAction {O : CoordinateRing FreeGroupOnNonzeroMatrices}
    (s : EquivariantCoordinates O) {x : CE s.dilationGroup} (h : cd s.dilationGroup x = 0)
    (g : G) : cd s.dilationGroup (s.formAction g x) = 0 := by rw [← s.formAction_cd, h, map_zero]

/-- Exceptional cusp coefficient. -/
def highestCoeff : Dual ℂ CurrentForms where
  toFun c := evalTwo 1 2 c E E
  map_add' := by simp
  map_smul' := by simp

/-- Complete obstruction to exactness in degree 2. -/
theorem two_exact (hc : c ∈ CurrentComponent 2 m) (cycle : cd currentGroup c = 0)
    (obs : m = 3 → ∀ g, highestCoeff (equivariantCoordinates_currentCoordinates.formAction g c) =
        0) :
    ∃ x ∈ CurrentComponent 1 m, cd currentGroup x = c := by
  by_cases z : c = 0
  · exact ⟨0, Submodule.zero_mem _, by rw [z, map_zero]⟩
  have h := (component_support equivariantCoordinates_currentCoordinates.positive hc z).1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
  have hj : 0 < j := by omega
  obtain ⟨l, e⟩ := skew_factor _ (trace_zero_lead cycle hj) (fun g => by
    rw [show g = g⁻¹⁻¹ by simp, ← evalTwo_formAction (by decide) hj]
    by_cases eq : j = 2
    · subst j; exact obs rfl _
    exact highestCoeff_zero (cycle_formAction equivariantCoordinates_currentCoordinates cycle _) hj eq)
  obtain ⟨x, hx, hf⟩ := evalOne_surj (show 0 < 1+j by omega) (-l)
  have lead : evalTwo 1 j (cd currentGroup x - c) = 0 := by
    rw [map_sub, e, sub_eq_zero]
    exact LinearMap.ext fun y => LinearMap.ext fun z => by
      rw [evalTwo_d (by decide) hj, hf, LinearMap.neg_apply, neg_neg]
      rfl
  refine ⟨x, hx, sub_eq_zero.mp (ext_evalTwo (Submodule.sub_mem _ (component_d hx) hc) ?_)⟩
  rintro (_|i) k hi hk eq y z
  · omega
  exact from_lead (by rw [map_sub, cd_cd, cycle, sub_self]) hk
    (by rwa [show i + k = j by omega]) y z

/-- Pinch scaling by two. -/
def twice : ℂˣ := Units.mk0 2 (by norm_num)

theorem twice_val : twice.val = 2 := rfl

theorem highestCoeff_twice (x : CurrentForms) :
    highestCoeff (equivariantCoordinates_currentCoordinates.formAction (diagFirst twice) x) =
      highestCoeff x / 4 := by
  change evalTwo 1 2 (equivariantCoordinates_currentCoordinates.formAction _ x) E E =
    evalTwo 1 2 x E E / 4
  rw [evalTwo_formAction (by decide) (by decide), ← map_inv, diagFirst_E,
    Units.val_inv_eq_inv_val, twice_val, map_smul, map_smul, LinearMap.smul_apply]
  simp only [smul_eq_mul]
  ring

private def productModesOneTwo : TracelessMatrix →ₗ[ℂ] TracelessMatrix →ₗ[ℂ] CurrentForms :=
  (LinearMap.mul ℂ CurrentForms).compl₁₂ (dualMode 1) (dualMode 2)

private theorem highestCoeff_unit : highestCoeff (productModesOneTwo F F) = 1 := by
  change evalTwo 1 2 (dualMode 1 F * dualMode 2 F) E E = 1
  rw [evalTwo_mul (currentComponent_dualMode ..) (currentComponent_dualMode ..),
    evalOne_zero (currentComponent_dualMode 2 F) (by decide : 2 ≠ 1),
    evalOne_dualMode (by decide), evalOne_dualMode (by decide), traceForm_F]
  simp [eStar, E]

private theorem low_vanish (b : TracelessMatrix →ₗ[ℂ] Dual ℂ TracelessMatrix)
    (cov : ∀ x y, b (adj (diagFirst twice) x) (adj (diagFirst twice) y) = b x y / 4)
    (start : b F F = 0) :
    b = 0 := by
  have e := diagFirst_E twice
  have f := diagFirst_F twice
  rw [twice_val] at e f
  have h : adj (diagFirst twice) H = (1:ℂ) • H := by rw [diagFirst_H,one_smul]
  have key {r s : ℂ} {x y : TracelessMatrix}
      (u : adj (diagFirst twice) x = r • x) (v : adj (diagFirst twice) y = s • y)
      (d : r*s ≠ 1/4) : b x y = 0 := by
    have z := cov x y
    rw [u, v, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at z
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr d)
    linear_combination z
  exact basis_ext
    (basis_ext (key e e (by norm_num)) (key e f (by norm_num)) (key e h (by norm_num)))
    (basis_ext (key f e (by norm_num)) start (key f h (by norm_num)))
    (basis_ext (key h e (by norm_num)) (key h f (by norm_num)) (key h h (by norm_num)))

private theorem vanishes (l : Dual ℂ CurrentForms)
    (cov : ∀ x, l (equivariantCoordinates_currentCoordinates.formAction (diagFirst twice) x) =
        l x / 4)
    (start : l (productModesOneTwo F F) = 0) (hc : c ∈ CurrentComponent 2 3) :
    l c = 0 := by
  have z : productModesOneTwo.compr₂ l = 0 :=
    low_vanish _ (fun x y => by
      simp only [productModesOneTwo, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
          LinearMap.mul_apply']
      rw [maps_dualMode (by decide), maps_dualMode (by decide),
        ← equivariantCoordinates_currentCoordinates.joint.forms_mul, cov]) start
  have term {f g : currentGroup.O} (hf : f ∈ weightSpace currentGroup 1)
      (hg : g ∈ weightSpace currentGroup 2) :
      l (currentGroup.tau True f * currentGroup.tau True g) = 0 := by
    obtain ⟨x, hx⟩ := dualMode_span (by decide) (component_tau True hf)
    obtain ⟨y, hy⟩ := dualMode_span (by decide) (component_tau True hg)
    rw [← hx, ← hy]
    exact LinearMap.congr_fun (LinearMap.congr_fun z x) y
  refine component_two equivariantCoordinates_currentCoordinates.positive hc (P := fun x => l x = 0)
    (map_zero _)
    (fun _ _ a b => by rw [map_add, a, b, add_zero]) ?_
  intro i j hi hj e f hf g hg
  rcases (show i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact term hf hg
  rw [currentGroup.tau_skew True trivial, map_neg, term hg hf, neg_zero]

private theorem highestCoeff_multiple {l : CurrentForms →ₗ[ℂ] CurrentForms}
    (h : equivariantCoordinates_currentCoordinates.formAction.Intertwines
      equivariantCoordinates_currentCoordinates.formAction l) :
    ∃ z, ∀ x ∈ CurrentComponent 2 3, highestCoeff (l x) = z * highestCoeff x := by
  let z := highestCoeff (l (productModesOneTwo F F))
  let b := (highestCoeff ∘ₗ l) - z • highestCoeff
  refine ⟨z, fun x hx => sub_eq_zero.mp (vanishes b ?_ ?_ hx)⟩
  · intro x
    simp only [b, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, h _ _,
        highestCoeff_twice,
      smul_eq_mul]
    ring
  · simp [b, z, highestCoeff_unit]

section
variable {N : Type} [Group N] {R : DilationGroup N} {d : ℕ}

abbrev Cycles (R : DilationGroup N) (d m : ℕ) := (R.form True).cycles (bidegree d m)

abbrev Boundaries (R : DilationGroup N) (d m : ℕ) := (R.form True).boundaries (bidegree d m)

theorem mem_cycles {x : CE R} : x ∈ Cycles R d m ↔ x ∈ Component R True d m ∧ cd R x = 0 :=
  (R.form True).mem_cycles

theorem mem_boundaries {x : CE R} :
    x ∈ Boundaries R (d+1) m ↔ ∃ y ∈ Component R True d m, cd R y = x := by
  rw [Boundaries, (R.form True).mem_boundaries, ← bidegree_step, add_sub_cancel_right]

end

theorem highestCoeff_simple (C : Submodule ℂ CurrentForms)
    (stable : equivariantCoordinates_currentCoordinates.formAction.Stable C)
    (lo : Boundaries currentGroup 2 m ≤ C) (hi : C ≤ Cycles currentGroup 2 m) :
    C ≤ Boundaries currentGroup 2 m ∨ (m = 3 ∧ Cycles currentGroup 2 m ≤ C) := by
  by_cases hm : m = 3
  case neg =>
    left
    intro c hc
    obtain ⟨d, h⟩ := mem_cycles.mp (hi hc)
    exact mem_boundaries.mpr (two_exact d h (fun e => (hm e).elim))
  subst m
  have inc := equivariantCoordinates_currentCoordinates.formAction.maps_sub C stable
  obtain ⟨r, hr, e⟩ :=
    equivariantCoordinates_currentCoordinates.joint.reductive.retraction inc Subtype.val_injective
  let p := C.subtype ∘ₗ r
  obtain ⟨z, hz⟩ := highestCoeff_multiple (inc.comp hr)
  by_cases h : z = 1
  · right
    subst z
    refine ⟨rfl, fun x hx => ?_⟩
    have hp : p x ∈ C := (r x).property
    obtain ⟨d, t⟩ := mem_cycles.mp (Submodule.sub_mem _ hx (hi hp))
    have a : x - p x ∈ C := by
      refine lo (mem_boundaries.mpr (two_exact d t (fun _ g => ?_)))
      rw [map_sub, map_sub]
      have pm :
          equivariantCoordinates_currentCoordinates.formAction.Intertwines
            equivariantCoordinates_currentCoordinates.formAction p := inc.comp hr
      rw [← pm]
      have q : highestCoeff (p (equivariantCoordinates_currentCoordinates.formAction g x)) = _ :=
        hz _ (equivariantCoordinates_currentCoordinates.formAction_component g (mem_cycles.mp hx).1)
      rw [q, one_mul, sub_self]
    simpa using C.add_mem a hp
  · left
    have kill {x : CurrentForms} (hx : x ∈ C) : highestCoeff x = 0 := by
      have eq : p x = x :=
        congrArg Subtype.val (LinearMap.congr_fun e ⟨x, hx⟩)
      have q : highestCoeff (p x) = _ := hz _ (mem_cycles.mp (hi hx)).1
      rw [eq] at q
      apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr h)
      linear_combination -q
    intro x hx
    obtain ⟨d, t⟩ := mem_cycles.mp (hi hx)
    exact mem_boundaries.mpr (two_exact d t (fun _ g => kill (stable g hx)))

end

end OAI.RepresentationTheory.CurrentAlgebra

/-! Invariant third cohomology of the positive loop vanishes. -/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

variable {d m i j k : ℕ} {c : CurrentForms}

def Invariant (c : CurrentForms) : Prop :=
  ∀ g, equivariantCoordinates_currentCoordinates.formAction g c = c

theorem Invariant.cd (h : Invariant c) : Invariant (cd currentGroup c) :=
  fun g => by rw [equivariantCoordinates_currentCoordinates.formAction_cd,h]

theorem Invariant.sub (h : Invariant c) {x : CurrentForms} (h' : Invariant x) : Invariant (c-x) :=
  fun g => by rw [map_sub, h, h']

private theorem Invariant.triple (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (h : Invariant c) (g : G) (x y z : TracelessMatrix) :
    evalThree i j k c (adj g x) (adj g y) (adj g z) = evalThree i j k c x y z := by
  rw [show g = g⁻¹⁻¹ by simp, ← evalThree_formAction hi hj hk, h]

private theorem Invariant.symmetric (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (h : Invariant c) :
    evalThree i j k c H E F = evalThree i k j c H E F := by
  rw [← Invariant.triple hi hj hk h swapBasis, swapBasis_H, swapBasis_E, swapBasis_F, map_neg,
    LinearMap.neg_apply, LinearMap.neg_apply, evalThree_swap, neg_neg, evalThree_cycle, evalThree_cycle]

private theorem kill_H (b : TracelessMatrix →ₗ[ℂ] Dual ℂ TracelessMatrix)
    (scale : ∀ x y, b (adj (diagFirst twice) x) (adj (diagFirst twice) y) = b x y)

    (flip : ∀ x y, -b (adj swapBasis x) (adj swapBasis y) = b x y)
    (z : b E F = 0) : b = 0 := by
  have hh : b H H = 0 := by
    have w := flip H H
    simp [swapBasis_H] at w
    linear_combination -w/2
  have fe : b F E = 0 := by rw [← flip,swapBasis_F,swapBasis_E,z,neg_zero]
  have e := diagFirst_E twice
  have f := diagFirst_F twice
  rw [twice_val] at e f
  have h : adj (diagFirst twice) H = (1:ℂ) • H := by rw [diagFirst_H,one_smul]
  have key {r s : ℂ} {x y : TracelessMatrix}
      (u : adj (diagFirst twice) x = r • x) (v : adj (diagFirst twice) y = s • y)
      (d : r*s ≠ 1) : b x y = 0 := by
    have w := scale x y
    rw [u, v, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at w
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr d)
    linear_combination w
  exact basis_ext
    (basis_ext (key e e (by norm_num)) z (key e h (by norm_num)))
    (basis_ext fe (key f f (by norm_num)) (key f h (by norm_num)))
    (basis_ext (key h e (by norm_num)) (key h f (by norm_num)) hh)

private theorem Invariant.entry (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (h : Invariant c) (z : evalThree i j k c H E F = 0) :
    evalThree i j k c = 0 := by
  have ht := Invariant.triple hi hj hk h
  have hz : evalThree i j k c H = 0 := kill_H _
    (fun x y => by simpa only [diagFirst_H] using ht (diagFirst twice) H x y)
    (fun x y => by simpa [swapBasis_H] using ht swapBasis H x y) z
  have push {v} (g) (e : evalThree i j k c v = 0) :
      evalThree i j k c (adj g v) = 0 :=
    LinearMap.ext fun y => LinearMap.ext fun w => by
      rw [← ht g⁻¹, RationalRep.inv_apply_apply, e]; rfl
  have f := push (lower (1/2)) hz
  rw [lower_H, show (2 : ℂ)*(1/2) = 1 by norm_num, one_smul, map_add, hz, zero_add] at f
  exact basis_ext (by rw [← swapBasis_F]; exact push swapBasis f) f hz

/-- A cocycle is determined by its entries with first input in weight one, since the Lie algebra
is generated in weight one. -/
private theorem evalThree_zero_of_first (cycle : cd currentGroup c = 0) (hj : 0 < j) (hk : 0 < k)
    (h : ∀ a b, 0 < a → 0 < b → a+b = i+j+k → evalThree 1 a b c = 0)
    (x y z : TracelessMatrix) : evalThree (i+1) j k c x y z = 0 := by
  induction i generalizing j k x y z with
  | zero =>
    rw [h j k hj hk (by omega)]
    rfl
  | succ i ih =>
    induction x using on_bracket with
    | add => simp [*]
    | base a b =>
      rw [add_comm (i+1) 1]
      have e := three_cocycle_identity cycle (Nat.succ_pos 0) (Nat.succ_pos i) hj hk a b y z
      rw [ih (j := 1+j) (by omega) hk (fun _ _ ha hb hab => h _ _ ha hb (by omega)),
        ih hj (k := 1+k) (by omega) (fun _ _ ha hb hab => h _ _ ha hb (by omega)),
        h (i+1) (j+k) (by omega) (by omega) (by omega),
        h j (i+1+k) hj (by omega) (by omega),
        h (i+1+j) k (by omega) hk (by omega)] at e
      simpa using e

private def partialPrimitive (p : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | a+1, b => partialPrimitive p a (b+1) - p a b

/-- Resolve a symmetric array as a sum of anti-diagonal values. -/
private theorem exists_skew_primitive (p : ℕ → ℕ → ℂ) (sym : ∀ i j, 0 < i → 0 < j → p i j = p j i) :
    ∃ t : ℕ → ℕ → ℂ, (∀ i j, t i j = -t j i) ∧
      ∀ i j, 0 < i → 0 < j → t 1 (i+j) + t i (1+j) + t j (1+i) = p i j := by
  let u (i j : ℕ) := (partialPrimitive p i j - partialPrimitive p j i) / 2
  have split (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
      u i (1+j) + u j (1+i) = p i j := by
    unfold u
    rw [add_comm 1 j, add_comm 1 i, partialPrimitive, partialPrimitive, sym j i hj hi]
    ring
  let slope (m : ℕ) := u 1 (m-1) / m
  refine ⟨(fun i j => u i j + ((i : ℂ)-j)*slope (i+j)), ?_, ?_⟩
  · intro i j
    dsimp only
    rw [add_comm j i]
    unfold u
    ring
  · intro i j hi hj
    dsimp only
    rw [show i+(1+j) = 1+(i+j) by omega, show j+(1+i) = 1+(i+j) by omega]
    have a : slope (1+(i+j)) * (↑(1+(i+j) : ℕ) : ℂ) = u 1 (i+j) := by
      have h : (↑(1+(i+j) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 1+(i+j) ≠ 0 by omega)
      unfold slope
      rw [div_mul_cancel₀ _ h, Nat.add_sub_cancel_left]
    push_cast at a ⊢
    linear_combination split i j hi hj - a

private def invariantTwoFormTerm (a b : ℕ) : CurrentForms :=
  dualMode a E * dualMode b F + dualMode a F * dualMode b E +
    (1/2 : ℂ) • (dualMode a H * dualMode b H)

private theorem currentComponent_invariantTwoFormTerm (a b : ℕ) :
    invariantTwoFormTerm a b ∈ CurrentComponent 2 (a+b) := by
  have term (x y : TracelessMatrix) : dualMode a x * dualMode b y ∈ CurrentComponent 2 (a+b) :=
    component_mul (d := 1) (e := 1) (currentComponent_dualMode a x) (currentComponent_dualMode b y)
  exact (CurrentComponent ..).add_mem ((CurrentComponent ..).add_mem (term E F) (term F E))
    ((CurrentComponent ..).smul_mem ((1 : ℂ)/2) (term H H))

private def evalTwoFormTerm (a b i j : ℕ) (x y : TracelessMatrix) : ℂ :=
  evalOne i (dualMode a E) x * evalOne j (dualMode b F) y +
    evalOne i (dualMode a F) x * evalOne j (dualMode b E) y +
    (1/2) * (evalOne i (dualMode a H) x * evalOne j (dualMode b H) y)

private theorem evalTwoFormTerm_eq (hi : 0 < i) (hj : 0 < j) (a b : ℕ) (x y : TracelessMatrix) :
    evalTwoFormTerm a b i j x y = if (a, b) = (i, j) then traceForm x y else 0 := by
  by_cases e : a = i
  case neg => simp [evalTwoFormTerm, e, evalOne_zero (currentComponent_dualMode _ _) e]
  subst a
  by_cases e : b = j
  case neg => simp [evalTwoFormTerm, e, evalOne_zero (currentComponent_dualMode _ _) e]
  subst b
  simp only [evalTwoFormTerm, evalOne_dualMode hi, evalOne_dualMode hj, ite_true]
  conv_rhs => rw [← of_basis x]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    traceForm_E, traceForm_F, traceForm_H]
  ring

private theorem evalTwo_invariantTwoFormTerm (hi : 0 < i) (hj : 0 < j) (a b : ℕ)
    (x y : TracelessMatrix) :
    evalTwo i j (invariantTwoFormTerm a b) x y =
      (if (a, b) = (i, j) then traceForm x y else 0) -
      (if (a, b) = (j, i) then traceForm y x else 0) := by
  rw [← evalTwoFormTerm_eq hi hj, ← evalTwoFormTerm_eq hj hi]
  simp only [evalTwoFormTerm, invariantTwoFormTerm, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, evalTwo_mul (currentComponent_dualMode ..) (currentComponent_dualMode ..)]
  ring

private theorem invariantTwoForm (m : ℕ) (t : ℕ → ℕ → ℂ) (skew : ∀ i j, t i j = -t j i) :
    ∃ w ∈ CurrentComponent 2 m, ∀ i j, 0 < i → 0 < j → i+j = m →
      ∀ x y, evalTwo i j w x y = t i j * traceForm x y := by
  refine ⟨∑ u ∈ Finset.antidiagonal m, (t u.1 u.2 / 2) • invariantTwoFormTerm u.1 u.2, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun u hu => ?_
    rw [← Finset.mem_antidiagonal.mp hu]
    exact Submodule.smul_mem _ _ (currentComponent_invariantTwoFormTerm u.1 u.2)
  · intro i j hi hj e x y
    have first : (i,j) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr e
    have last : (j, i) ∈ Finset.antidiagonal m :=
      Finset.mem_antidiagonal.mpr ((add_comm j i).trans e)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, evalTwo_invariantTwoFormTerm hi hj, Prod.mk.eta, mul_sub, Finset.sum_sub_distrib,
      mul_ite,mul_zero,Finset.sum_ite_eq',ite_eq_left first,ite_eq_left last]
    rw [traceForm_comm y x, skew j i]
    ring

theorem invariant_three_cocycle_exact (hc : c ∈ CurrentComponent 3 m)
    (cycle : cd currentGroup c = 0) (calm : Invariant c) :
    c ∈ Boundaries currentGroup 3 m := by
  have one := Nat.succ_pos 0
  obtain ⟨t, skew, hit⟩ := exists_skew_primitive (fun i j => evalThree 1 i j c H E F / 2)
    (fun i j hi hj => by rw [Invariant.symmetric one hi hj calm])
  obtain ⟨w, hw, q⟩ := invariantTwoForm m t skew
  have calm_w : Invariant w := by
    intro g
    refine sub_eq_zero.mp (ext_evalTwo (Submodule.sub_mem _
          (equivariantCoordinates_currentCoordinates.formAction_component g hw) hw) ?_)
    intro i j hi hj e x y
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, evalTwo_formAction hi hj,
      q i j hi hj e, q i j hi hj e, traceForm_adj, sub_self]
  have matches_lead (i j) (hi : 0 < i) (hj : 0 < j) (e : 1+i+j = m) :
      evalThree 1 i j (cd currentGroup w - c) = 0 := by
    refine Invariant.entry one hi hj (calm_w.cd.sub calm) ?_
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      evalThree_cd one hi hj,
      q 1 (i+j) one (by omega) (by omega),
      q i (1+j) hi (by omega) (by omega),
      q j (1+i) hj (by omega) (by omega),bracket_EF,bracket_HF,bracket_HE]
    have he : traceForm E F = 1 := (traceForm_E F)
    have hh : traceForm H H = 2 := (traceForm_H H).trans (by change (2 : ℂ)*1 = 2; rw [mul_one])
    rw [map_neg, map_smul, map_smul, he, traceForm_comm F E, he, hh]
    simp only [smul_eq_mul]
    linear_combination 2 * (hit i j hi hj)
  refine mem_boundaries.mpr ⟨w, hw, sub_eq_zero.mp (by_evalThree
    (Submodule.sub_mem _ (component_d hw) hc) ?_)⟩
  rintro (_|i) j k hi hj hk e x y z
  · omega
  exact evalThree_zero_of_first (by rw [map_sub, cd_cd, cycle, sub_self]) hj hk
    (fun _ _ ha hb hab => matches_lead _ _ ha hb (by omega)) x y z

end

end OAI.RepresentationTheory.CurrentAlgebra
