import OAI.RepresentationTheory.CurrentAlgebra.TraceForm
import OAI.RepresentationTheory.Graded.DilationActions

/-!
Primitive coordinates and the conjugation action on linear forms on traceless matrices.
-/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2

open OAI.Algebra.BigradedComplex Graded

/-- Affine space of letters. -/
def linearCoordinates : CoordinateRing TracelessMatrix :=
  Algebra.adjoin ℂ (Set.range fun l : Dual ℂ TracelessMatrix => (l : TracelessMatrix → ℂ))

theorem poly_letter : IsPolynomial linearCoordinates (fun v => v) := by
  have term (l : Dual ℂ TracelessMatrix) (x : TracelessMatrix) :
      IsPolynomial linearCoordinates (fun v => l v • x) :=
    IsPolynomial.gen (show (l : TracelessMatrix → ℂ) ∈ linearCoordinates by apply Algebra.subset_adjoin; exact ⟨l, rfl⟩) x
  exact (((term eStar E).add (term fStar F)).add (term hStar H)).congr of_basis

theorem reg_letter {X : Type} {P : CoordinateRing X} {v : X → TracelessMatrix} :
    IsRegular P linearCoordinates v ↔ IsPolynomial P v := by
  refine ⟨fun h => poly_letter.comp h, fun h => IsRegular.adjoin ?_⟩
  rintro _ ⟨l, rfl⟩
  exact IsPolynomial.scalar.mp (h.map l)

private theorem letter_derivative {f : TracelessMatrix → ℂ} (h : f ∈ linearCoordinates) :
    ∃ l : Dual ℂ TracelessMatrix, ∀ v : TracelessMatrix, ∃ p, IsPolynomial line p ∧
      ∀ z : ℂ, f (z • v) = f 0 + z * (l v + z * p z) := by
  induction h using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact ⟨l, fun v => ⟨_, IsPolynomial.const 0, by simp⟩⟩
  | algebraMap c =>
    exact ⟨0, fun v => ⟨_, IsPolynomial.const 0, by simp⟩⟩
  | add f g _ _ ih ih' =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨m, hm⟩ := ih'
    refine ⟨l + m, fun v => ?_⟩
    obtain ⟨_, hp, p⟩ := hl v
    obtain ⟨_, hq, q⟩ := hm v
    exact ⟨_, hp.add hq, fun z => by simp only [Pi.add_apply, p, q, LinearMap.add_apply]; ring⟩
  | mul f g _ _ ih ih' =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨m, hm⟩ := ih'
    refine ⟨g 0 • l + f 0 • m, fun v => ?_⟩
    obtain ⟨_, hp, p⟩ := hl v
    obtain ⟨_, hq, q⟩ := hm v
    refine ⟨_, ((hp.mul (IsPolynomial.const (g 0))).add ((IsPolynomial.const (f 0)).mul hq)).add
      (((IsPolynomial.const (l v)).add (line_var.mul hp)).mul ((IsPolynomial.const (m v)).add (line_var.mul hq))),
      fun z => ?_⟩
    simp only [Pi.mul_apply, p, q, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

theorem linear_letter {f : TracelessMatrix → ℂ} (h : f ∈ linearCoordinates) (h0 : f 0 = 0)
    (h1 : ∀ (t : ℂˣ) (v : TracelessMatrix), f (t.val • v) = t.val * f v) :
    ∃ l : Dual ℂ TracelessMatrix, ∀ v, f v = l v := by
  obtain ⟨l, hl⟩ := letter_derivative h
  refine ⟨l, fun v => ?_⟩
  obtain ⟨p, hp, eq⟩ := hl v
  have a := line_eval_zero ((IsPolynomial.const (l v)).add (line_var.mul hp))
  have b := line_eval_zero (IsPolynomial.const (O := line) (f v))
  rw [zero_mul, add_zero] at a
  refine b.symm.trans (Eq.trans ?_ a)
  apply congrArg
  funext t
  specialize eq t.val
  rw [h1, h0, zero_add] at eq
  exact mul_left_cancel₀ t.ne_zero eq

abbrev FreeGroupOnNonzeroMatrices := FreeGroup { v : TracelessMatrix // v ≠ 0 }

def γ (v : TracelessMatrix) : FreeGroupOnNonzeroMatrices :=
  if h : v = 0 then 1 else FreeGroup.of ⟨v, h⟩

theorem γ_zero : γ 0 = 1 := by simp [γ]

variable {N : Type} [Group N]

theorem letter_induction {p : FreeGroupOnNonzeroMatrices → Prop} (letter : ∀ v, p (γ v))
    (mul : ∀ x y, p x → p y → p (x*y)) (inv : ∀ x, p x → p x⁻¹) (x : FreeGroupOnNonzeroMatrices) :
      p x := by
  refine FreeGroup.induction_on x (γ_zero ▸ letter 0) (fun v => ?_) (fun _ => inv _) mul
  simpa [γ, v.property] using letter v.val

def γLift (f : TracelessMatrix → N) : FreeGroupOnNonzeroMatrices →* N :=
  FreeGroup.lift (fun v => f v.val)

theorem γLift_apply {f : TracelessMatrix → N} (h : f 0 = 1) (v : TracelessMatrix) :
    γLift f (γ v) = f v := by
  unfold γ
  split
  · subst v; rw [map_one, h]
  · exact FreeGroup.lift_apply_of

theorem γ_ext (f g : FreeGroupOnNonzeroMatrices →* N) (h : ∀ v, f (γ v) = g (γ v))
    (x : FreeGroupOnNonzeroMatrices) :
    f x = g x := by
  induction x using letter_induction with
  | letter v => exact h v
  | mul => simp [*]
  | inv => simp [*]

def dilation (t : ℂ) : FreeGroupOnNonzeroMatrices →* FreeGroupOnNonzeroMatrices :=
  γLift (fun v => γ (t • v))

def conjugation (g : G) : FreeGroupOnNonzeroMatrices →* FreeGroupOnNonzeroMatrices :=
  γLift (fun v => γ (adj g v))

theorem dilation_γ (t : ℂ) (v : TracelessMatrix) : dilation t (γ v) = γ (t • v) :=
  γLift_apply (f := fun v => γ (t • v)) (by rw [smul_zero, γ_zero]) v

theorem conjugation_γ (g : G) (v : TracelessMatrix) : conjugation g (γ v) = γ (adj g v) :=
  γLift_apply (f := fun v => γ (adj g v)) (by rw [map_zero, γ_zero]) v

theorem dilation_one (x : FreeGroupOnNonzeroMatrices) : dilation 1 x = x :=
  γ_ext _ (.id _) (by simp [dilation_γ]) x

theorem dilation_zero (x : FreeGroupOnNonzeroMatrices) : dilation 0 x = 1 :=
  γ_ext (dilation 0) 1 (by simp [dilation_γ, γ_zero]) x

theorem dilation_mul (s t : ℂ) (x : FreeGroupOnNonzeroMatrices) :
    dilation (s*t) x = dilation s (dilation t x) :=
  γ_ext _ ((dilation s).comp (dilation t)) (by simp [dilation_γ, mul_smul]) x

theorem conjugation_one (x : FreeGroupOnNonzeroMatrices) : conjugation 1 x = x :=
  γ_ext _ (.id _) (by simp [conjugation_γ]) x

theorem conjugation_mul (g h : G) (x : FreeGroupOnNonzeroMatrices) :
    conjugation (g*h) x = conjugation g (conjugation h x) :=
  γ_ext _ ((conjugation g).comp (conjugation h)) (by simp [conjugation_γ, adj.mul]) x

theorem conjugation_dilation (g : G) (t : ℂ) (x : FreeGroupOnNonzeroMatrices) :
    conjugation g (dilation t x) = dilation t (conjugation g x) :=
  γ_ext ((conjugation g).comp (dilation t)) ((dilation t).comp (conjugation g))
    (by simp [conjugation_γ, dilation_γ]) x

structure GradedCoordinates (O : CoordinateRing FreeGroupOnNonzeroMatrices) : Prop where
  regular : RegularGroup O
  reg_dilation : IsRegular (line.prod O) O (fun p => dilation p.1 p.2)

structure AdmissibleCoordinates (O : CoordinateRing FreeGroupOnNonzeroMatrices) :
    Prop extends GradedCoordinates O where
  reg_γ : IsRegular linearCoordinates O γ
  dyadic : ∀ {f}, f ∈ O → ∀ v, f (γ ((2 : ℂ) • v)) = f (γ v * γ v)

variable {O P : CoordinateRing FreeGroupOnNonzeroMatrices}

abbrev GradedCoordinates.dilationGroup (k : GradedCoordinates O) :
    DilationGroup FreeGroupOnNonzeroMatrices where
  O := O
  regular := k.regular
  dilate := dilation
  dilate_one := dilation_one
  dilate_mul := dilation_mul
  reg_dilate := k.reg_dilation

theorem GradedCoordinates.positive (k : GradedCoordinates O) : k.dilationGroup.Positive :=
  dilation_zero

theorem GradedCoordinates.arrow (k : GradedCoordinates O) (l : GradedCoordinates P) (h : O ≤ P) :
    l.dilationGroup.DilationMap k.dilationGroup (.id _) :=
  ⟨@h, fun _ _ => rfl⟩

/-- Image algebra by precomposition. -/
def pullCoords {X Y : Type} (A : CoordinateRing Y) (f : X → Y) : CoordinateRing X :=
  A.map (IsRegular.pre f)

variable {X Y Z : Type} {A : CoordinateRing X} {B : CoordinateRing Y} {C : CoordinateRing Z}

theorem reg_pullCoords (B : CoordinateRing Y) (f : X → Y) : IsRegular (pullCoords B f) B f :=
  fun g h => ⟨g, h, rfl⟩

theorem reg_into_pullCoords {g : X → Y} {f : Z → X}
    (h : IsRegular C B (fun z => g (f z))) : IsRegular C (pullCoords B g) f := by
  rintro _ ⟨_, h', rfl⟩
  exact h h'

theorem pullCoords_le {f : X → Y} (h : IsRegular A B f) : pullCoords B f ≤ A :=
  reg_into_pullCoords (f := fun x => x) h

theorem reg_eq {f g : X → Y} (h : IsRegular A B f) (e : ∀ x, f x = g x) : IsRegular A B g :=
  funext e ▸ h

theorem regular_pullCoords [Group X] [Group Y] (r : RegularGroup B) (f : X →* Y) :
    RegularGroup (pullCoords B f) where
  reg_mul := reg_into_pullCoords <|
    reg_eq (r.reg_mul.comp (((reg_pullCoords B f).comp IsRegular.fst).pair ((reg_pullCoords B f).comp IsRegular.snd)))
      (fun _ => (map_mul f _ _).symm)
  reg_inv := reg_into_pullCoords <|
    reg_eq (r.reg_inv.comp (reg_pullCoords B f)) (fun _ => (map_inv f _).symm)

theorem admissibleCoordinates_pullCoords (R : DilationGroup N) (p : FreeGroupOnNonzeroMatrices →* N)
    (scale : ∀ t x, p (dilation t x) = R.dilate t (p x))
    (letter : IsRegular linearCoordinates R.O (fun v => p (γ v)))
    (double : ∀ (f : R.O) (v : TracelessMatrix),
      ev (p (γ ((2 : ℂ) • v))) f = ev (p (γ v * γ v)) f) :
    AdmissibleCoordinates (pullCoords R.O p) where
  regular := regular_pullCoords R.regular p
  reg_dilation := reg_into_pullCoords <| reg_eq
    (R.reg_dilate.comp (IsRegular.fst.pair ((reg_pullCoords R.O p).comp IsRegular.snd)))
    (fun _ => (scale _ _).symm)
  reg_γ := reg_into_pullCoords letter
  dyadic := by
    rintro _ ⟨f, h, rfl⟩ v
    exact double ⟨f, h⟩ v

theorem reg_of_le {A' : CoordinateRing X} (h : A ≤ A') : IsRegular A' A (fun x => x) := @h

theorem reg_sSup {s : Set (CoordinateRing Y)} {f : X → Y}
    (h : ∀ B ∈ s, IsRegular A B f) : IsRegular A (sSup s) f := by
  change sSup s ≤ A.comap (IsRegular.pre f)
  exact sSup_le fun _ hb => h _ hb

theorem GradedCoordinates.sSup {s : Set (CoordinateRing FreeGroupOnNonzeroMatrices)}
    (h : ∀ P ∈ s, GradedCoordinates P) :
    GradedCoordinates (sSup s) where
  regular := {
    reg_mul := reg_sSup fun P hp =>
      let r := reg_of_le (le_sSup hp)
      (h P hp).regular.reg_mul.comp ((r.comp IsRegular.fst).pair (r.comp IsRegular.snd))
    reg_inv := reg_sSup fun P hp =>
      (h P hp).regular.reg_inv.comp (reg_of_le (le_sSup hp)) }
  reg_dilation := reg_sSup fun P hp =>
    (h P hp).reg_dilation.comp (IsRegular.fst.pair ((reg_of_le (le_sSup hp)).comp IsRegular.snd))

def doubling (v : TracelessMatrix) : CoordinateRing FreeGroupOnNonzeroMatrices :=
  (Pi.evalAlgHom ℂ _ (γ ((2 : ℂ) • v))).equalizer
    (Pi.evalAlgHom ℂ _ (γ v * γ v))

theorem AdmissibleCoordinates.sSup {s : Set (CoordinateRing FreeGroupOnNonzeroMatrices)}
    (h : ∀ P ∈ s, AdmissibleCoordinates P) :
    AdmissibleCoordinates (sSup s) where
  toGradedCoordinates := .sSup fun _ hp => (h _ hp).toGradedCoordinates
  reg_γ := reg_sSup fun _ hp => (h _ hp).reg_γ
  dyadic hf v :=
    (show _ ≤ doubling v from sSup_le (fun _ hp _ hg => (h _ hp).dyadic hg v)) hf

private theorem maximal : AdmissibleCoordinates (sSup {P | AdmissibleCoordinates P}) := .sSup (fun _ h => h)

def free : DilationGroup FreeGroupOnNonzeroMatrices := maximal.toGradedCoordinates.dilationGroup

theorem admissibleCoordinates_free : AdmissibleCoordinates free.O := maximal

theorem free_positive : free.Positive := dilation_zero

theorem AdmissibleCoordinates.le_free (c : AdmissibleCoordinates O) : O ≤ free.O :=
  le_sSup (s := {P | AdmissibleCoordinates P}) c

theorem GradedCoordinates.admissibleCoordinates (k : GradedCoordinates O) (h : O ≤ free.O) :
    AdmissibleCoordinates O where
  toGradedCoordinates := k
  reg_γ := (reg_of_le h).comp admissibleCoordinates_free.reg_γ
  dyadic hf := admissibleCoordinates_free.dyadic (h hf)

theorem free_conjugation (g : G) : IsRegular free.O free.O (conjugation g) := by
  have c : AdmissibleCoordinates (pullCoords free.O (conjugation g)) :=
    admissibleCoordinates_pullCoords free _ (conjugation_dilation g)
    (reg_eq (admissibleCoordinates_free.reg_γ.comp (reg_letter.mpr (poly_letter.map (adj g))))
      (fun v => (conjugation_γ g v).symm))
    (fun f v => by rw [conjugation_γ, map_smul, map_mul, conjugation_γ]; exact admissibleCoordinates_free.dyadic f.property _)
  exact (reg_pullCoords ..).comp (reg_of_le c.le_free)

/-- Sum of letters in a word. -/
def sumGenerators (x : FreeGroupOnNonzeroMatrices) : TracelessMatrix :=
  (γLift Multiplicative.ofAdd x).toAdd

theorem sumGenerators_mul (x y : FreeGroupOnNonzeroMatrices) :
    sumGenerators (x*y) = sumGenerators x + sumGenerators y := by
  simp [sumGenerators]

theorem sumGenerators_inv (x : FreeGroupOnNonzeroMatrices) :
    sumGenerators x⁻¹ = - sumGenerators x := by
  simp [sumGenerators]

theorem sumGenerators_one : sumGenerators 1 = 0 := by simp [sumGenerators]

theorem sumGenerators_γ (v : TracelessMatrix) : sumGenerators (γ v) = v := by
  rw [sumGenerators, γLift_apply rfl]; rfl

theorem sumGenerators_dilation (t : ℂ) (x : FreeGroupOnNonzeroMatrices) :
    sumGenerators (dilation t x) = t • sumGenerators x := by
  induction x using letter_induction <;>
    simp [dilation_γ, sumGenerators_γ, sumGenerators_mul, sumGenerators_inv, smul_add, *]

theorem sumGenerators_conjugation (g : G) (x : FreeGroupOnNonzeroMatrices) :
    sumGenerators (conjugation g x) = adj g (sumGenerators x) := by
  induction x using letter_induction <;>
    simp [conjugation_γ, sumGenerators_γ, sumGenerators_mul, sumGenerators_inv, *]

def additiveCoordinates : CoordinateRing FreeGroupOnNonzeroMatrices :=
  pullCoords linearCoordinates sumGenerators

theorem reg_additiveCoordinates {p : X → FreeGroupOnNonzeroMatrices} :
    IsRegular A additiveCoordinates p ↔ IsPolynomial A (fun x => sumGenerators (p x)) :=
  ⟨fun h => reg_letter.mp ((reg_pullCoords _ _).comp h), fun h => reg_into_pullCoords
      (reg_letter.mpr h)⟩

theorem poly_additiveCoordinates : IsPolynomial additiveCoordinates sumGenerators :=
  reg_additiveCoordinates.mp IsRegular.id

theorem admissibleCoordinates_additiveCoordinates : AdmissibleCoordinates additiveCoordinates where
  regular := {
    reg_mul := reg_additiveCoordinates.mpr <|
      ((poly_additiveCoordinates.comp IsRegular.fst).add (poly_additiveCoordinates.comp IsRegular.snd)).congr
        (fun _ => (sumGenerators_mul ..).symm)
    reg_inv := reg_additiveCoordinates.mpr <| poly_additiveCoordinates.neg.congr (fun _ => (sumGenerators_inv _).symm) }
  reg_dilation := reg_additiveCoordinates.mpr <|
    ((line_var.comp IsRegular.fst).smul (poly_additiveCoordinates.comp IsRegular.snd)).congr
      (fun _ => (sumGenerators_dilation ..).symm)
  reg_γ := reg_additiveCoordinates.mpr <| poly_letter.congr (fun v => (sumGenerators_γ v).symm)
  dyadic := by
    rintro _ ⟨f, h, rfl⟩ v
    show f (sumGenerators _) = f (sumGenerators _)
    rw [sumGenerators_γ, sumGenerators_mul, sumGenerators_γ, two_smul]

theorem free_contains_linearCoordinates : IsPolynomial free.O sumGenerators :=
  poly_additiveCoordinates.mono admissibleCoordinates_additiveCoordinates.le_free

structure EquivariantCoordinates (O : CoordinateRing FreeGroupOnNonzeroMatrices) :
    Prop extends GradedCoordinates O where
  le_free : O ≤ free.O
  reg_conjugation : IsRegular ((coord True).prod O) O (fun p => conjugation p.1 p.2)
  polynomial_sumGenerators : IsPolynomial O sumGenerators

theorem equivariantCoordinates_additiveCoordinates :
    EquivariantCoordinates additiveCoordinates where
  toGradedCoordinates := admissibleCoordinates_additiveCoordinates.toGradedCoordinates
  le_free := admissibleCoordinates_additiveCoordinates.le_free
  reg_conjugation := reg_additiveCoordinates.mpr <|
    ((poly_additiveCoordinates.comp IsRegular.snd).app (l := fun p => adj p.1)
      (fun v => (adj.poly v).comp IsRegular.fst)).congr (fun _ => (sumGenerators_conjugation ..).symm)
  polynomial_sumGenerators := poly_additiveCoordinates

namespace EquivariantCoordinates

theorem admissibleCoordinates (h : EquivariantCoordinates O) : AdmissibleCoordinates O :=
  h.toGradedCoordinates.admissibleCoordinates h.le_free

theorem sSup {s : Set (CoordinateRing FreeGroupOnNonzeroMatrices)}
    (h : ∀ P ∈ s, EquivariantCoordinates P) (ne : s.Nonempty) :
    EquivariantCoordinates (_root_.SupSet.sSup s) where
  toGradedCoordinates := .sSup fun _ hp => (h _ hp).toGradedCoordinates
  le_free := sSup_le (fun _ hp => (h _ hp).le_free)
  reg_conjugation := reg_sSup fun _ hp =>
    (h _ hp).reg_conjugation.comp (IsRegular.fst.pair ((reg_of_le (le_sSup hp)).comp IsRegular.snd))
  polynomial_sumGenerators := ne.elim (fun _ hp => (h _ hp).polynomial_sumGenerators.mono (le_sSup hp))

theorem free_arrow (h : EquivariantCoordinates O) : free.DilationMap h.dilationGroup (.id _) :=
  h.toGradedCoordinates.arrow admissibleCoordinates_free.toGradedCoordinates h.le_free

end EquivariantCoordinates

end

end OAI.RepresentationTheory.CurrentAlgebra

/-! The reduced coproduct. -/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2

open OAI.Algebra.BigradedComplex Graded

variable {N T : Type} [Group N] [Group T] (R : DilationGroup N) {S : DilationGroup T}

abbrev weightSpace (R : DilationGroup N) (n : ℕ) : Submodule ℂ R.O :=
  R.levels.component (loopDegree n)

theorem unit_weight {n : ℕ} (hn : n ≠ 0) {f : R.O} (hf : f ∈ weightSpace R n) : ev 1 f = 0 := by
  refine R.ev_unit_eq_zero hf ?_
  intro h
  have := congrArg Prod.snd h
  simp only [loop_Q, Prod.snd_zero] at this
  omega

theorem mem_weight (n : ℕ) (f : R.O) :
    f ∈ weightSpace R n ↔
      ∀ t : ℂˣ, ∀ x : N, ev (R.dilate t.val x) f = t.val ^ n * ev x f := by
  unfold weightSpace
  rw [R.mem_loop]
  simp only [zpow_natCast]

variable {A : CoordinateRing N}

def removeConstant (A : CoordinateRing N) : A →ₗ[ℂ] A :=
  LinearMap.id - (ev 1).toLinearMap.smulRight 1

theorem removeConstant_def (f : A) : removeConstant A f = f - ev 1 f • 1 := rfl

theorem ev_removeConstant (x : N) (f : A) : ev x (removeConstant A f) = ev x f - ev 1 f := by
  simp [removeConstant_def]

theorem removeConstant_self {f : A} (h : ev 1 f = 0) : removeConstant A f = f := by
  simp [removeConstant_def, h]

theorem removeConstant_weight_zero (h : R.Positive) {f : R.O} (hf : f ∈ weightSpace R 0) :
    removeConstant R.O f = 0 := by
  rw [removeConstant_def, R.positive_scalar h
      (by simpa only [weightSpace, Nat.cast_zero, loop_zero] using hf), sub_self]

theorem graded_removeConstant : Graded.PreservesDegree R.levels R.levels (removeConstant R.O) :=
  graded_iff.mpr (fun z f => ev_ext fun x => by simp [ev_removeConstant])

def reducedCoproduct : R.O →ₗ[ℂ] R.O ⊗[ℂ] R.O :=
  TensorProduct.map (removeConstant _) (removeConstant _) ∘ₗ R.regular.right.coact

theorem ev_removeConstant_tensor (t : A ⊗[ℂ] A) (x y : N) :
    ev y (evalTensor x (TensorProduct.map (removeConstant A) (removeConstant A) t)) =
      ev y (evalTensor x t) - ev 1 (evalTensor x t) - ev y (evalTensor 1 t) +
        ev 1 (evalTensor 1 t) := by
  induction t with
  | tmul => simp [ev_removeConstant]; ring
  | add => simp only [map_add, *]; ring

theorem ev_reducedCoproduct (f : R.O) (x y : N) :
    ev y (evalTensor x (reducedCoproduct R f)) =
      ev (y*x) f - ev x f - ev y f + ev 1 f := by
  simp [reducedCoproduct, ev_removeConstant_tensor]
  change ev (y * x) f - ev (1 * x) f = _
  rw [one_mul]

variable {R}

theorem reducedCoproduct_pull {p : N →* T} (h : R.DilationMap S p) (f : S.O) :
    reducedCoproduct R (h.reg.pull f) =
      TensorProduct.map h.reg.pull.toLinearMap h.reg.pull.toLinearMap (reducedCoproduct S f) :=
  evalTensor_ext fun x => ev_ext fun y => by simp [evalTensor_map,ev_reducedCoproduct]

theorem on_reducedCoproduct (h : R.Positive) {n : ℕ} {f : R.O} (hf : f ∈ weightSpace R n)
    {p : R.O ⊗[ℂ] R.O → Prop}
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (tmul : ∀ a b, 0 < a → 0 < b → a+b = n →
      ∀ x ∈ weightSpace R a, ∀ y ∈ weightSpace R b, p (x ⊗ₜ[ℂ] y)) :
    p (reducedCoproduct R f) := by
  rw [reducedCoproduct, LinearMap.comp_apply]
  refine on_tmul (P := fun t => p (TensorProduct.map (removeConstant _) (removeConstant _) t))
    (R.compat_right.coact hf) (by rwa [map_zero]) ?_ ?_
  · intro x y hx hy
    rw [map_add]; exact add _ _ hx hy
  · intro i j e x hx y hy
    rw [TensorProduct.map_tmul]
    by_cases hcx : removeConstant R.O x = 0
    · rwa [hcx, TensorProduct.zero_tmul]
    by_cases hcy : removeConstant R.O y = 0
    · rwa [hcy, TensorProduct.tmul_zero]
    obtain ⟨a, rfl⟩ := R.within (graded_removeConstant R hx) hcx
    obtain ⟨b, rfl⟩ := R.within (graded_removeConstant R hy) hcy
    refine tmul a b ?_ ?_ ?_ _ (graded_removeConstant R hx) _ (graded_removeConstant R hy)
    · exact Nat.pos_of_ne_zero (by rintro rfl; exact hcx (removeConstant_weight_zero R h hx))
    · exact Nat.pos_of_ne_zero (by rintro rfl; exact hcy (removeConstant_weight_zero R h hy))
    · have := congrArg Prod.snd e
      simp only [Prod.snd_add, loop_Q] at this
      omega

theorem reducedCoproduct_one (h : R.Positive) {f : R.O} (hf : f ∈ weightSpace R 1) :
    reducedCoproduct R f = 0 := by
  refine on_reducedCoproduct (p := fun t => t = 0) h hf rfl ?_ ?_
  · rintro _ _ rfl rfl; exact add_zero _
  · intros; omega

def Primitive (f : A) : Prop :=
  ∀ x y : N, ev (x*y) f = ev x f + ev y f

theorem Primitive.one {f : A} (h : Primitive f) : ev 1 f = 0 := by
  simpa using h 1 1

theorem primitive_iff {f : R.O} :
    Primitive f ↔ ev 1 f = 0 ∧ reducedCoproduct R f = 0 := by
  refine ⟨fun h => ⟨h.one, evalTensor_ext (fun x => ev_ext fun y => ?_)⟩, ?_⟩
  · rw [ev_reducedCoproduct, h y x, h.one, map_zero, map_zero]; ring
  · rintro ⟨ho, hr⟩ x y
    have := ev_reducedCoproduct R f y x
    rw [hr, ho, map_zero, map_zero] at this
    linear_combination -this

theorem primitive_one (h : R.Positive) {f : R.O} (hf : f ∈ weightSpace R 1) : Primitive f :=
  primitive_iff.mpr ⟨unit_weight R (by decide) hf, reducedCoproduct_one h hf⟩

variable {O : CoordinateRing FreeGroupOnNonzeroMatrices}

theorem Primitive.ext {f : O} (hf : Primitive f) (g : FreeGroupOnNonzeroMatrices → ℂ)
    (hg : ∀ x y, g (x*y) = g x + g y)
    (letter : ∀ v, ev (γ v) f = g (γ v)) (x : FreeGroupOnNonzeroMatrices) :
    ev x f = g x := by
  induction x using letter_induction with
  | letter v => exact letter v
  | mul x y ih ih' => rw [hf x y,hg,ih,ih']
  | inv x ih =>
    have := letter 0
    rw [γ_zero, ← mul_inv_cancel x, hf x x⁻¹, hg, ih] at this
    exact add_left_cancel this

theorem double_ne {n : ℕ} (h : n ≠ 1) : (2 : ℂ)^n - 2 ≠ 0 := by
  rw [Ne, sub_eq_zero]
  intro e
  refine h (Nat.pow_right_injective (le_refl 2) ?_)
  simp only [pow_one]
  exact_mod_cast e

theorem AdmissibleCoordinates.primitive_unique (c : AdmissibleCoordinates O)
    {n : ℕ} (hn : n ≠ 1) {f : O} (hf : f ∈ weightSpace c.dilationGroup n) (hp : Primitive f) :
    f = 0 := by
  refine ev_ext fun x => (hp.ext (fun _ => 0) (by simp) ?_ x).trans (map_zero _).symm
  intro v
  have hd : ev (γ ((2 : ℂ) • v)) f = ev (γ v * γ v) f := c.dyadic f.property v
  rw [← dilation_γ, hp (γ v) (γ v)] at hd
  have hw : ev (dilation 2 (γ v)) f = 2^n * ev (γ v) f :=
    (mem_weight ..).mp hf (Units.mk0 2 (by norm_num)) (γ v)
  exact (mul_eq_zero.mp (show ((2 : ℂ)^n - 2) * ev (γ v) f = 0 by
    rw [sub_mul, ← hw, hd]; ring)).resolve_left (double_ne hn)

theorem AdmissibleCoordinates.linear (c : AdmissibleCoordinates O)
    {f : O} (hf : f ∈ weightSpace c.dilationGroup 1) :
    ∃ l : Dual ℂ TracelessMatrix, ∀ x, ev x f = l (sumGenerators x) := by
  have hp := primitive_one c.positive hf
  have h : (fun v => ev (γ v) f) ∈ linearCoordinates := c.reg_γ f.property
  obtain ⟨l, hl⟩ := linear_letter h (by rw [γ_zero]; exact hp.one) (fun t v => by
    rw [← dilation_γ]
    have := (mem_weight ..).mp hf t (γ v)
    rw [pow_one] at this; exact this)
  exact ⟨l, hp.ext (fun x => l (sumGenerators x)) (by simp [sumGenerators_mul]) (fun v => by rw [sumGenerators_γ]; exact hl v)⟩

theorem AdmissibleCoordinates.inj (c : AdmissibleCoordinates O) {n : ℕ} (hn : 1 < n) :
    Function.Injective (reducedCoproduct c.dilationGroup ∘ₗ
        (weightSpace c.dilationGroup n).subtype) :=
  (injective_iff_map_eq_zero _).mpr fun f hf =>
    Subtype.ext (c.primitive_unique (by omega) f.property
      (primitive_iff.mpr ⟨unit_weight _ (by omega) f.property,hf⟩))

theorem free_conjugation_arrow (g : G) : free.DilationMap free (conjugation g) :=
  ⟨free_conjugation g, conjugation_dilation g⟩

private theorem conjugation_aux (n : ℕ) (f : free.O) (hf : f ∈ weightSpace free n) :
    IsPolynomial (coord True) (fun g => (free_conjugation g).pull f) := by
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases z : n = 0
    · subst n
      have hf' : f ∈ free.levels.component 0 := by
        simpa only [weightSpace, Nat.cast_zero, loop_zero] using hf
      conv => enter [2, g]; rw [← free.positive_scalar free_positive hf', map_smul, map_one]
      exact IsPolynomial.const _
    by_cases u : n = 1
    · subst n
      obtain ⟨l, hl⟩ := admissibleCoordinates_free.linear hf
      have p : IsPolynomial ((coord True).prod free.O)
          (fun z => ev (conjugation z.1 z.2) f) :=
        (((free_contains_linearCoordinates.comp IsRegular.snd).app (l := fun z => adj z.1)
          (fun v => (adj.poly v).comp IsRegular.fst)).map l).congr
            (fun z => by rw [hl, sumGenerators_conjugation])
      exact IsPolynomial.comap free.O.val.toLinearMap Subtype.val_injective p.curry
    let F (g : G) : weightSpace free n := ⟨_, (free_conjugation_arrow g).pull hf⟩
    suffices IsPolynomial (coord True) F from this.map (weightSpace free n).subtype
    let : AddCommGroup (free.O ⊗[ℂ] free.O) := inferInstance
    refine IsPolynomial.comap (reducedCoproduct free ∘ₗ (weightSpace free n).subtype)
      (admissibleCoordinates_free.inj (show 1 < n by omega)) ?_
    let p (t) := IsPolynomial (coord True) (fun g => TensorProduct.map
      (free_conjugation g).pull.toLinearMap (free_conjugation g).pull.toLinearMap t)
    suffices p (reducedCoproduct free f) from
      this.congr fun g => (reducedCoproduct_pull (free_conjugation_arrow g) f).symm
    refine on_reducedCoproduct free_positive hf (p := p) ?_ ?_ ?_
    · simp only [p, map_zero]; exact IsPolynomial.const 0
    · intro x y hx hy
      simp only [p, map_add]; exact IsPolynomial.add hx hy
    · intro a b ha hb he x hx y hy
      simp only [p, TensorProduct.map_tmul]
      exact (ih a (by omega) x hx).tmul (ih b (by omega) y hy)

theorem equivariantCoordinates_free : EquivariantCoordinates free.O where
  toGradedCoordinates := admissibleCoordinates_free.toGradedCoordinates
  le_free := le_rfl
  reg_conjugation := by
    suffices ∀ f : free.O, IsPolynomial (coord True) (fun g => (free_conjugation g).pull f) by
      intro f hf
      exact ((this ⟨f, hf⟩).map free.O.val.toLinearMap).uncurry
        (fun g => poly_ev ((free_conjugation g).pull ⟨f, hf⟩)) |>.coord
    intro f
    induction f using free.induction with
    | loop => exact conjugation_aux _ _ ‹_›
    | add _ _ h h' => simp only [map_add]; exact h.add h'
  polynomial_sumGenerators := free_contains_linearCoordinates

namespace EquivariantCoordinates
variable (g : EquivariantCoordinates O)

/-- Weight-one coordinate given by trace pairing. -/
def linearCoordinate : TracelessMatrix →ₗ[ℂ] O where
  toFun v := ⟨fun x => traceForm v (sumGenerators x), (g.polynomial_sumGenerators.map (traceForm v)).coord⟩
  map_add' v w := Subtype.ext (funext fun _ => by rw [map_add]; rfl)
  map_smul' c v := Subtype.ext (funext fun _ => by rw [map_smul]; rfl)

theorem ev_linearCoordinate (v : TracelessMatrix) (x : FreeGroupOnNonzeroMatrices) :
    ev x (g.linearCoordinate v) = traceForm v (sumGenerators x) := rfl

theorem linearCoordinate_weight (v : TracelessMatrix) :
    g.linearCoordinate v ∈ weightSpace g.dilationGroup 1 := by
  rw [mem_weight]
  intro t x
  change ev (dilation t.val x) (g.linearCoordinate v) = _
  simp [ev_linearCoordinate, sumGenerators_dilation]

theorem linearCoordinate_conjugation (a : G) (v : TracelessMatrix)
    (x : FreeGroupOnNonzeroMatrices) :
    ev x (g.linearCoordinate (adj a v)) = ev (conjugation a⁻¹ x) (g.linearCoordinate v) := by
  rw [ev_linearCoordinate, ev_linearCoordinate, sumGenerators_conjugation, ← traceForm_adj a v,
      RationalRep.apply_inv_apply]

theorem linearCoordinate_inj : Function.Injective g.linearCoordinate :=
  fun _ _ h => traceForm_injective (LinearMap.ext fun v => by
    have := congrArg (ev (γ v)) h
    rwa [ev_linearCoordinate, ev_linearCoordinate, sumGenerators_γ] at this)

theorem linearCoordinate_surj {f : O} (hf : f ∈ weightSpace g.dilationGroup 1) :
    ∃ v, g.linearCoordinate v = f := by
  obtain ⟨l, hl⟩ := g.admissibleCoordinates.linear hf
  obtain ⟨v, rfl⟩ := traceForm_surjective l
  exact ⟨v, ev_ext fun x => (hl x).symm⟩

end EquivariantCoordinates

/-- Criterion for a smaller group. -/
theorem reads_of_weight
    (h : ∀ f ∈ weightSpace free 1, f.val ∈ O) : IsPolynomial O sumGenerators := by
  refine reg_letter.mp (IsRegular.adjoin ?_)
  rintro _ ⟨l, rfl⟩
  obtain ⟨v, rfl⟩ := traceForm_surjective l
  exact h _ (equivariantCoordinates_free.linearCoordinate_weight v)

end

end OAI.RepresentationTheory.CurrentAlgebra
