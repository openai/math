module

public import OAI.NumberTheory.RankCircuits.XL.North.Prime
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Algebra.Module.End
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes}
  {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type}

variable {D : ι → End ℤ_[p] H}
  {l : List (Option ι)} {n m d : ℕ} {x y : H}
  {g : End ℤ_[p] H}

variable (D)

/-- Depth alphabet, augmented by scalar `p`. -/
def letter : Option ι → End ℤ_[p] H
  | none => (p.val : End ℤ_[p] H)
  | some i => D i

/-- Product in list order (rightmost operator acts first). -/
def word (l : List (Option ι)) : End ℤ_[p] H :=
  (l.map (letter D)).prod

/-- Depth at most `d`. -/
def Cool (d : ℕ) (x : H) : Prop :=
  ∀ l : List (Option ι), l.length = d → word D l x = 0

/-- The submodule of depth at most `d`. -/
def chill (d : ℕ) : Submodule ℤ_[p] H where
  carrier := {x | Cool D d x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' hx hy _ hw := by rw [map_add, hx _ hw, hy _ hw, add_zero]
  smul_mem' _ _ hx _ hw := by rw [map_smul, hx _ hw, smul_zero]

@[simp] lemma letter_some (i : ι) : letter D (some i) = D i := rfl
@[simp] lemma letter_none : letter D none = (p.val : End ℤ_[p] H) := rfl

@[simp] lemma word_nil : word D [] = 1 := rfl

@[simp] lemma word_cons (i : Option ι) (l) :
    word D (i :: l) = letter D i * word D l := rfl

@[simp] lemma word_append (l m) :
    word D (l ++ m) = word D l * word D m := by simp [word]

@[simp] lemma word_replicate (n) (i : Option ι) :
    word D (List.replicate n i) = letter D i ^ n := by simp [word]

lemma word_replicate_none (n) :
    word D (List.replicate n none) = ((p.val ^ n : ℕ) : End ℤ_[p] H) := by simp

lemma word_replicate_none_apply (n) (x : H) :
    word D (List.replicate n none) x = (p.val ^ n) • x := by
  rw [word_replicate_none, End.natCast_apply]

@[simp] lemma cool_zero (d) : Cool D d 0 := (chill D d).zero_mem

variable {D}

@[simp] lemma mem_chill : x ∈ chill D d ↔ Cool D d x := Iff.rfl

lemma Cool.add (hx : Cool D d x) (hy : Cool D d y) : Cool D d (x + y) :=
  (chill D d).add_mem hx hy

lemma Cool.neg (hx : Cool D d x) : Cool D d (-x) :=
  (chill D d).neg_mem hx

lemma Cool.sub (hx : Cool D d x) (hy : Cool D d y) : Cool D d (x - y) :=
  (chill D d).sub_mem hx hy

lemma Cool.smul (a : ℤ_[p]) (hx : Cool D d x) : Cool D d (a • x) :=
  (chill D d).smul_mem a hx

lemma Cool.nsmul (n : ℕ) (hx : Cool D d x) : Cool D d (n • x) :=
  (chill D d).nsmul_mem hx n

lemma Cool.sum {s : Finset κ} {f : κ → H} (hf : ∀ i ∈ s, Cool D d (f i)) :
    Cool D d (∑ i ∈ s, f i) :=
  (chill D d).sum_mem hf

@[simp] lemma cool_zero_iff : Cool D 0 x ↔ x = 0 :=
  ⟨fun hx => hx [] rfl, fun h => h ▸ cool_zero D _⟩

lemma Cool.kill (hx : Cool D d x) (l) (hd : d ≤ l.length) :
    word D l x = 0 := by
  rw [← List.take_append_drop (l.length - d) l, word_append, End.mul_apply,
    hx _ (by rw [List.length_drop]; omega), map_zero]

lemma Cool.mono (hx : Cool D m x) (h : m ≤ n) : Cool D n x :=
  fun l hl => hx.kill l (by omega)

lemma Cool.killed (hx : Cool D d x) : p.val ^ d • x = 0 := by
  rw [← word_replicate_none_apply D]
  exact hx _ (by simp)

lemma Cool.read (hx : Cool D d x) (l) :
    Cool D (d - l.length) (word D l x) := by
  intro v hv
  rw [← End.mul_apply, ← word_append]
  exact hx.kill _ (by rw [List.length_append]; omega)

lemma Cool.hit (hx : Cool D d x) (i) :
    Cool D (d-1) (letter D i x) := by simpa using hx.read [i]

lemma Cool.down (hx : Cool D d x) (i) : Cool D (d-1) (D i x) :=
  hx.hit (some i)

lemma Cool.mulP (hx : Cool D d x) : Cool D (d-1) (p.val • x) := by
  simpa [End.natCast_apply] using hx.hit none

lemma Cool.mulPow (hx : Cool D d x) (n : ℕ) : Cool D (d-n) (p.val ^ n • x) := by
  simpa only [word_replicate_none_apply, List.length_replicate] using hx.read (List.replicate n none)

lemma cool_add_iff :
    Cool D (m+n) x ↔ ∀ l : List (Option ι), l.length = n → Cool D m (word D l x) := by
  constructor
  · intro hx l hl
    exact (hx.read l).mono (by omega)
  · intro h l hl
    rw [← List.take_append_drop m l, word_append, End.mul_apply]
    exact h _ (by rw [List.length_drop]; omega) _ (List.length_take_of_le (by omega))

lemma cool_succ_iff :
    Cool D (n+1) x ↔ ∀ i, Cool D n (letter D i x) := by
  refine ⟨fun hx i => hx.hit i, fun h => cool_add_iff.mpr fun l hl => ?_⟩
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hl
  simpa using h i

lemma cool_succ_iff' :
    Cool D (n+1) x ↔ Cool D n (p.val • x) ∧ ∀ i, Cool D n (D i x) := by
  simp [cool_succ_iff, Option.forall, End.natCast_apply]

lemma cool_one_iff :
    Cool D 1 x ↔ ∀ i, letter D i x = 0 := by simp [cool_succ_iff]

lemma cool_one_iff' :
    Cool D 1 x ↔ p.val • x = 0 ∧ ∀ i, D i x = 0 := by simp [cool_succ_iff']

lemma commute_letter (h : ∀ i, Commute g (D i)) (i) : Commute g (letter D i) := by
  cases i with
  | some j => exact h j
  | none => exact (Nat.cast_commute _ _).symm

lemma commute_word (h : ∀ i, Commute g (D i)) (l) : Commute g (word D l) := by
  apply Commute.list_prod_right
  simp +contextual [commute_letter h]

lemma commute_word_apply (h : ∀ i, Commute g (D i)) (l) (x : H) :
    g (word D l x) = word D l (g x) := by
  rw [← End.mul_apply, (commute_word h l).eq]; rfl

lemma Cool.map (hx : Cool D d x) (h : ∀ i, Commute g (D i)) : Cool D d (g x) := by
  intro l hl
  rw [← commute_word_apply h, hx l hl, map_zero]

section

variable {G : Type} [AddCommGroup G] [Module ℤ_[p] G] {E : κ → End ℤ_[p] G}

/-- Transfer along a relation, allowing zeroed letters and different alphabets. -/
lemma Cool.transfer {y : G} (hx : Cool D d x) (R : H → G → Prop)
    (r : R x y) (rz : ∀ {y}, R 0 y → y = 0)
    (rp : ∀ {x y}, R x y → R (p.val • x) (p.val • y))
    (rd : ∀ {x y}, R x y → ∀ i, E i y = 0 ∨ ∃ j, R (D j x) (E i y)) :
    Cool E d y := by
  induction d generalizing x y with
  | zero =>
    obtain rfl := cool_zero_iff.mp hx
    exact cool_zero_iff.mpr (rz r)
  | succ d ih =>
    refine cool_succ_iff'.mpr ⟨ih hx.mulP (rp r), fun i => ?_⟩
    obtain h | ⟨j, hj⟩ := rd r i
    · rw [h]; exact cool_zero _ _
    · exact ih (hx.down j) hj

end

variable {M N : Submodule ℤ_[p] H}

/-- Depth letters preserve submodule. -/
def Holds (D : ι → End ℤ_[p] H) (M : Submodule ℤ_[p] H) : Prop :=
  ∀ i, ∀ ⦃x⦄, x ∈ M → D i x ∈ M

lemma Holds.inf (hM : Holds D M) (hN : Holds D N) : Holds D (M ⊓ N) :=
  fun i _ hx => ⟨hM i hx.1, hN i hx.2⟩

lemma Holds.hit (h : Holds D M) (i) (hx : x ∈ M) : letter D i x ∈ M := by
  cases i with
  | none => simpa [End.natCast_apply] using M.nsmul_mem hx p.val
  | some i => exact h i hx

lemma Holds.read (h : Holds D M) (l) (hx : x ∈ M) : word D l x ∈ M := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact h.hit i ih

lemma holds_chill : Holds D (chill D d) :=
  fun i _ hx => ((mem_chill.mp hx).down i).mono (Nat.sub_le ..)

end OAI.NumberTheory.RankCircuits.XL.Iw
