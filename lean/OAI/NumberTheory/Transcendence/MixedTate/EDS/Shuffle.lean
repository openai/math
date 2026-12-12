module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Shuffle
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# The shuffle algebra and its convergent-word subalgebras

Here `x` and `y` are represented by `false` and `true` respectively.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS

open Curves

variable (K : Type*) [CommRing K]

/-- Binary words with coefficients. Multiplication will be shuffle. -/
def H := List Bool →₀ K
  deriving AddCommGroup, Module K

theorem shuffleSum_assoc {α M : Type*} [AddCommMonoid M] (f : List α → M) (u v w : List α) :
    shuffleSum (fun x => shuffleSum f x w) u v =
      shuffleSum (fun y => shuffleSum f u y) v w := by
  induction u generalizing f v w with
  | nil => simp
  | cons a u hu =>
    induction v generalizing f w with
    | nil => simp
    | cons b v hv =>
      induction w generalizing f with
      | nil => simp
      | cons c w hw =>
        let fa := fun x => f (a :: x)
        let fc := fun x => f (c :: x)
        have A := hu fa (b::v) (c::w)
        rw [shuffleSum_cons_cons _ b c] at A
        have C := hw fc
        rw [shuffleSum_cons_cons _ a b] at C
        rw [shuffleSum_cons_cons, shuffleSum_cons_cons _ b c]
        simp only [shuffleSum_cons_cons, shuffleSum_add]
        rw [A, hv (fun x => f (b :: x)) (c::w), ← C]
        simp only [fa, fc, add_assoc, add_left_comm, add_comm]

def word (w : List Bool) : H K := Finsupp.single w 1

variable {K}

namespace H

variable {M : Type*} [AddCommMonoid M] [Module K M]

def lift (f : List Bool → M) : H K →ₗ[K] M :=
  Finsupp.lift M K _ f

@[simp] theorem lift_word (f : List Bool → M) (w : List Bool) :
    lift f (word K w) = f w := by
  exact congrFun ((Finsupp.lift M K _).symm_apply_apply f) w

@[elab_as_elim] theorem induction_word {motive : H K → Prop} (P : H K)
    (word : ∀ w, motive (word K w))
    (zero : motive 0)
    (add : ∀ P Q, motive P → motive Q → motive (P + Q))
    (smul : ∀ (c : K) P, motive P → motive (c • P)) :
    motive P := by
  refine Finsupp.induction_linear P zero add ?_
  intro w c
  have he : c • Finsupp.single w 1 = Finsupp.single w c := by simp
  rw [← he]
  exact smul _ _ (word _)

/-- Shuffle multiplication as a bilinear map. -/
def product : H K →ₗ[K] H K →ₗ[K] H K :=
  lift fun u => lift (shuffleSum (word K) u)

instance : Mul (H K) := ⟨fun x y => product x y⟩

theorem word_mul (u v : List Bool) :
    word K u * word K v = shuffleSum (word K) u v := by
  change product _ _ = _
  simp [product]

theorem comm (P Q : H K) : product P Q = product Q P := by
  induction P using induction_word with
  | word u =>
    induction Q using induction_word with
    | word v => simpa [product] using shuffleSum_comm (word K) u v
    | _ => simp [*]
  | _ => simp [*]

theorem assoc (P Q R : H K) :
    product (product P Q) R = product P (product Q R) := by
  induction P using induction_word with
  | word u =>
    induction Q using induction_word with
    | word v =>
      induction R using induction_word with
      | word w =>
        have m (u v) : product (word K u) (word K v) = _ := word_mul u v
        change product.flip (word K w) _ = _
        simp only [m, map_shuffleSum]
        simpa [m] using shuffleSum_assoc (word K) u v w
      | _ => simp [*]
    | _ => simp [*]
  | _ => simp [*]

theorem unit (P : H K) : product P (word K []) = P := by
  induction P using induction_word with
  | word u => simp [product]
  | _ => simp [*]

instance : CommRing (H K) where
  __ := (inferInstance : AddCommGroup (H K))
  one := word K []
  mul_comm := comm
  mul_assoc := assoc
  one_mul P := (comm _ _).trans (unit P)
  mul_one := unit
  left_distrib P := map_add (product P)
  right_distrib P Q R := map_add (product.flip R) P Q
  mul_zero P := map_zero (product P)
  zero_mul P := map_zero (product.flip P)

theorem mul_eq (P Q : H K) : P * Q = product P Q := rfl

instance : Algebra K (H K) := Algebra.ofModule
  (fun r x y => by rw [mul_eq, mul_eq]; exact map_smul (product.flip y) r x)
  (fun r x y => by rw [mul_eq, mul_eq]; exact map_smul (product x) r y)

attribute [irreducible] product

end H

theorem word_nil : word K [] = 1 := rfl

variable (K)

/-- Span of words meeting a condition. -/
def supported (p : List Bool → Prop) : Submodule K (H K) :=
  Submodule.span K (word K '' {w | p w})

variable {K} {p q : List Bool → Prop}

theorem word_mem {w} (hw : p w) : word K w ∈ supported K p :=
  Submodule.subset_span ⟨_, hw, rfl⟩

theorem supported_le (U : Submodule K (H K)) (h : ∀ w, p w → word K w ∈ U) :
    supported K p ≤ U :=
  Submodule.span_le.mpr (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)

theorem supported_mul {P Q : H K} (hP : P ∈ supported K p) (hQ : Q ∈ supported K q)
    (W : Submodule K (H K))
    (hr : ∀ u v, p u → q v → ∀ w ∈ shuffles u v, word K w ∈ W) :
    P * Q ∈ W := by
  refine supported_le (W.comap (LinearMap.mulRight K Q)) ?_ hP
  intro u hu
  refine supported_le (W.comap (LinearMap.mulLeft K (word K u))) ?_ hQ
  intro v hv
  change word K u * word K v ∈ W
  rw [H.word_mul]
  apply list_sum_mem
  simpa using hr u v hu hv

variable (K)

def supportedAlg (p : List Bool → Prop) (hn : p [])
    (hs : ∀ u v, p u → p v → ∀ w ∈ shuffles u v, p w) : Subalgebra K (H K) where
  __ := (supported K p).toAddSubmonoid
  one_mem' := word_mem hn
  mul_mem' hP hQ := supported_mul hP hQ (supported K p)
    (fun u v hu hv w hw => word_mem (hs u v hu hv w hw))
  algebraMap_mem' c := Algebra.smul_def c (1 : H K) |>.trans (mul_one _) ▸
    (supported K p).smul_mem c (show 1 ∈ supported K p from word_mem hn)

/-- Membership in the usual word bases. -/
def EndY (w : List Bool) : Prop := w.getLast? ≠ some false

def Admissible (w : List Bool) : Prop := EndY w ∧ w.head? ≠ some true

lemma EndY.tail {a : Bool} {u} (h : EndY (a :: u)) : EndY u := by
  cases u <;> simp_all [EndY]

lemma EndY.cons {a : Bool} {u} (h : EndY u) (hpos : 0 < u.length) : EndY (a :: u) := by
  cases u <;> simp_all [EndY]

theorem end_shuffles (u v : List Bool) (hu : EndY u) (hv : EndY v) :
    ∀ w ∈ shuffles u v, EndY w := by
  induction u, v using shuffles_induction with
  | nil_left => simpa
  | nil_right => simpa
  | cons a u b v h g =>
    simp only [shuffles_cons_cons, List.mem_append, List.mem_map]
    rintro _ (⟨w, hw, rfl⟩|⟨w, hw, rfl⟩)
    · exact (h hu.tail hv w hw).cons (by rw [length_of_mem_shuffles hw, List.length_cons]; omega)
    · exact (g hu hv.tail w hw).cons (by rw [length_of_mem_shuffles hw, List.length_cons]; omega)

theorem admissible_shuffles (u v : List Bool) (hu : Admissible u) (hv : Admissible v)
    (w) (hw : w ∈ shuffles u v) : Admissible w := by
  refine ⟨end_shuffles u v hu.1 hv.1 w hw, ?_⟩
  rcases u with _ | ⟨a,u⟩
  · simp at hw; subst w; exact hv.2
  rcases v with _ | ⟨b,v⟩
  · simp at hw; subst w; exact hu.2
  simp only [shuffles_cons_cons, List.mem_append, List.mem_map] at hw
  rcases hw with (⟨_, -, rfl⟩|⟨_, -, rfl⟩)
  · exact hu.2
  · exact hv.2

lemma admissible_nil : Admissible [] := by simp [Admissible, EndY]

/-- The shuffle subalgebras in the statement, given by spans. -/
def H1 : Subalgebra K (H K) :=
  supportedAlg K EndY admissible_nil.1 end_shuffles

def H0 : Subalgebra K (H K) :=
  supportedAlg K Admissible admissible_nil admissible_shuffles

lemma le_H1 : H0 K ≤ H1 K :=
  supported_le (p := Admissible) (supported K EndY) fun _ h => word_mem h.1

def forget : H0 K →ₐ[K] H1 K := Subalgebra.inclusion (le_H1 K)

def y : H1 K :=
  ⟨word K [true], word_mem (by simp [EndY] : EndY [true])⟩

/-! ## Indexing words by lists of naturals

In the EDS namespace, our index entries start at **0** (to represent a
1): i.e. the entry `i` codes a letter $z_{i+1}$ in the notation of the paper.
Order: decreasing summation convention (leftmost = largest summation
variable). `index` translates to actual positive entries in the increasing
convention of the paper.
-/

def spell (u : List ℕ) : List Bool :=
  u.flatMap (fun i => List.replicate i false ++ [true])

def index (u : List ℕ) : List ℕ :=
  (u.map Nat.succ).reverse

@[simp] lemma spell_nil : spell [] = [] := rfl

@[simp] lemma spell_cons (i : ℕ) (u) :
    spell (i :: u) = List.replicate i false ++ true :: spell u := by simp [spell]

@[simp] lemma spell_append (u v : List ℕ) : spell (u ++ v) = spell u ++ spell v := by
  simp [spell]

def Conv (u : List ℕ) : Prop := u.head? ≠ some 0

@[simp] lemma conv_cons {i : ℕ} {u} : Conv (i :: u) ↔ i ≠ 0 := by simp [Conv]

@[simp] lemma conv_nil : Conv [] := by simp [Conv]

lemma end_spell (u : List ℕ) : EndY (spell u) := by
  induction u using List.reverseRecOn with
  | nil => exact admissible_nil.1
  | append_singleton => simp [EndY]

@[simp] lemma admissible_spell (u : List ℕ) : Admissible (spell u) ↔ Conv u := by
  simp only [Admissible, end_spell, true_and]
  rcases u with _ | ⟨(_|i),u⟩ <;> simp [List.replicate_succ]

@[simp] lemma spell_eq_nil {u : List ℕ} : spell u = [] ↔ u = [] := by cases u <;> simp

lemma spell_succ (i : ℕ) (u) : spell ((i+1)::u) = false :: spell (i::u) := by
  simp only [spell_cons, List.replicate_succ, List.cons_append]

def bump : List ℕ → List ℕ
  | [] => []
  | i::u => (i+1)::u

/-- Reads off the indices from a word ending in `true`. -/
def parse : List Bool → List ℕ
  | [] => []
  | false :: w => bump (parse w)
  | true :: w => 0 :: parse w

@[simp] lemma parse_spell (u : List ℕ) : parse (spell u) = u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    induction i with
    | zero => simp [parse, ih]
    | succ i ih => rw [spell_succ, parse, ih]; rfl

lemma spell_parse {w} (hw : EndY w) : spell (parse w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    specialize ih hw.tail
    cases a with
    | true => simp [parse, ih]
    | false =>
      rcases h : parse w with _ | ⟨i,u⟩
      · rw [h, spell_nil] at ih
        exact False.elim (hw (by rw [← ih]; rfl))
      · rw [h] at ih
        rw [parse, h, bump, spell_succ, ih]

lemma spell_injective : Function.Injective spell :=
  Function.LeftInverse.injective parse_spell

def Y (u : List ℕ) : H1 K := ⟨word K (spell u), word_mem (end_spell u)⟩

abbrev Index := {u // Conv u}

/-- Admissible word as a generator of the underlying module.
This is the *formal* Z; a hom to the numbers will encode evaluation. -/
def Z (i : Index) : H0 K :=
  ⟨word K (spell i.1), word_mem ((admissible_spell _).2 i.2)⟩

def unitIndex : Index := ⟨[], conv_nil⟩

def twoIndex : Index := ⟨[1], by simp⟩

@[simp] lemma Y_nil : Y K [] = 1 := rfl

@[simp] lemma Y_zero : Y K [0] = y K := rfl

@[simp] lemma Z_unitIndex : Z K unitIndex = 1 := rfl

@[simp] lemma forget_Z (i : Index) : forget K (Z K i) = Y K i.val := rfl

/-! Linear extension. -/

variable {K} {M : Type*} [AddCommMonoid M] [Module K M]

def extend (f : Index → M) : H0 K →ₗ[K] M := by
  classical
  exact (H.lift fun w => if h : Conv (parse w) then f ⟨_, h⟩ else 0).comp
    (H0 K).val.toLinearMap

@[simp] lemma extend_Z (f : Index → M) (i) : extend f (Z K i) = f i := by
  simp [extend, Z, i.property]

lemma Z_span (U : Submodule K (H0 K)) (h : ∀ i, Z K i ∈ U) (P : H0 K) : P ∈ U := by
  have hs : (H0 K).toSubmodule ≤ U.map (H0 K).val.toLinearMap := by
    refine supported_le _ fun w hw => ?_
    obtain ⟨i, rfl⟩ : ∃ i, spell i = w := ⟨_, spell_parse hw.1⟩
    exact ⟨_, h ⟨i, (admissible_spell _).1 hw⟩, rfl⟩
  obtain ⟨Q, hQ, e⟩ := hs P.prop
  exact Subtype.ext e ▸ hQ

lemma Y_span (U : Submodule K (H1 K)) (h : ∀ u, Y K u ∈ U) (P : H1 K) : P ∈ U := by
  have hs : (H1 K).toSubmodule ≤ U.map (H1 K).val.toLinearMap := by
    refine supported_le _ fun w hw => ?_
    obtain ⟨i, rfl⟩ : ∃ i, spell i = w := ⟨_, spell_parse hw⟩
    exact ⟨_, h i, rfl⟩
  obtain ⟨Q, hQ, e⟩ := hs P.prop
  exact Subtype.ext e ▸ hQ

lemma Z_ext {f g : H0 K →ₗ[K] M} (h : ∀ i, f (Z K i) = g (Z K i)) : f = g :=
  LinearMap.ext <| Z_span (f.eqLocus g) h

lemma Y_ext {f g : H1 K →ₗ[K] M} (h : ∀ i, f (Y K i) = g (Y K i)) : f = g :=
  LinearMap.ext <| Y_span (f.eqLocus g) h

end OAI.NumberTheory.Transcendence.MixedTate.EDS
