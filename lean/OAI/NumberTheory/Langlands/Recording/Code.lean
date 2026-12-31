module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Int.Basic

/-! # Separating codes of signs -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Recording

variable {X Y : Type*}

/-- Laws for a separating code of parities. -/
structure IsCode (H : Set (X → Bool)) : Prop where
  zero : (fun _ => false) ∈ H
  xor_mem : ∀ g ∈ H, ∀ h ∈ H, (fun x => g x ^^ h x) ∈ H
  sep (x y : X) : (∀ g ∈ H, g x = g y) → x = y

def zsign (b : Bool) : ℤ := if b then -1 else 1

lemma zsign_inj : Function.Injective zsign := by
  rintro (_|_) (_|_) <;> decide

@[simp] lemma zsign_false : zsign false = 1 := rfl
@[simp] lemma zsign_true : zsign true = -1 := rfl
@[simp] lemma zsign_xor (a b : Bool) : zsign (a ^^ b) = zsign a * zsign b := by
  cases a <;> cases b <;> rfl

variable {I : Type*} [Fintype I]

def parity (f : I → Bool) : Bool :=
  if ∏ i, zsign (f i) = 1 then false else true

lemma zsign_parity (f : I → Bool) :
    zsign (parity f) = ∏ i, zsign (f i) := by
  classical
  have : ∏ i, zsign (f i) = 1 ∨ ∏ i, zsign (f i) = -1 := by
    induction Finset.univ (α := I) using Finset.induction_on with
    | empty => simp
    | insert i _ h ih =>
      rw [Finset.prod_insert h]
      rcases ih with e|e <;> rw [e] <;> cases f i <;> decide
  rcases this with e|e <;> unfold parity <;> rw [e] <;> decide

lemma parity_false : parity (fun _ : I => false) = false := by
  apply zsign_inj; simp [zsign_parity]

lemma parity_xor (f g : I → Bool) :
    parity (fun i => f i ^^ g i) = (parity f ^^ parity g) := by
  apply zsign_inj; simp [zsign_parity, Finset.prod_mul_distrib]

lemma parity_single (f : I → Bool) (i : I) (h : ∀ j, j ≠ i → f j = false) :
    parity f = f i := by
  apply zsign_inj
  rw [zsign_parity]
  exact Finset.prod_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj => by
    rw [h j hj, zsign_false]

lemma parity_perm (f : I → Bool) (p : Equiv.Perm I) :
    parity (fun i => f (p i)) = parity f := by
  apply zsign_inj; rw [zsign_parity, zsign_parity]
  exact Equiv.prod_comp p (fun i => zsign (f i))

namespace Code

def pull (H : Set (Y → Bool)) (p : X → Y) : Set (X → Bool) :=
  {g | ∃ h ∈ H, g = fun x => h (p x)}

def pair (H : Set (X → Bool)) (K : Set (Y → Bool)) : Set (X × Y → Bool) :=
  {f | ∃ g ∈ H, ∃ h ∈ K, f = fun z => g z.1 ^^ h z.2}

def pi (H : I → Set (X → Bool)) : Set ((I → X) → Bool) :=
  {f | ∃ g : I → X → Bool, (∀ i, g i ∈ H i) ∧ f = fun z => parity (fun i => g i (z i))}

end Code

namespace IsCode

lemma univ : IsCode (Set.univ : Set (X → Bool)) where
  zero := trivial
  xor_mem _ _ _ _ := trivial
  sep x y h := by
    classical
    simpa using h (fun z => decide (x = z)) trivial

lemma pull {H : Set (Y → Bool)} (h : IsCode H) {p : X → Y} (hp : Function.Injective p) :
    IsCode (Code.pull H p) where
  zero := ⟨_, h.zero, rfl⟩
  xor_mem := by
    rintro _ ⟨_,h₁,rfl⟩ _ ⟨_,h₂,rfl⟩
    exact ⟨_,h.xor_mem _ h₁ _ h₂,rfl⟩
  sep _ _ hxy := hp (h.sep _ _ fun g hg => hxy _ ⟨g,hg,rfl⟩)

lemma pair {H : Set (X → Bool)} {K : Set (Y → Bool)} (h : IsCode H) (k : IsCode K) :
    IsCode (Code.pair H K) where
  zero := ⟨_, h.zero, _, k.zero, rfl⟩
  xor_mem := by
    rintro _ ⟨g₁,h₁,f₁,k₁,rfl⟩ _ ⟨g₂,h₂,f₂,k₂,rfl⟩
    refine ⟨_,h.xor_mem _ h₁ _ h₂,_,k.xor_mem _ k₁ _ k₂,?_⟩
    funext z
    have : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
    exact this ..
  sep _ _ hxy := by
    refine Prod.ext (h.sep _ _ fun g hg => ?_) (k.sep _ _ fun f hf => ?_)
    · simpa using hxy _ ⟨g,hg,_,k.zero,rfl⟩
    · simpa using hxy _ ⟨_,h.zero,f,hf,rfl⟩

lemma pi_single {H : I → Set (X → Bool)} (h : ∀ i, IsCode (H i)) {i : I}
    {g : X → Bool} (hg : g ∈ H i) :
    (fun z => g (z i)) ∈ Code.pi H := by
  classical
  refine ⟨fun j => if j = i then g else fun _ => false, ?_, ?_⟩
  · intro j
    by_cases e : j = i
    · subst j; simpa
    · simpa [e] using (h j).zero
  · funext z
    rw [parity_single _ i (by intros; simp [*])]
    simp

lemma pi {H : I → Set (X → Bool)} (h : ∀ i, IsCode (H i)) :
    IsCode (Code.pi H) where
  zero := ⟨fun _ _ => false, fun i => (h i).zero, funext fun _ => parity_false.symm⟩
  xor_mem := by
    rintro _ ⟨g₁,h₁,rfl⟩ _ ⟨g₂,h₂,rfl⟩
    exact ⟨fun i x => g₁ i x ^^ g₂ i x, fun i => (h i).xor_mem _ (h₁ i) _ (h₂ i),
      funext fun _ => (parity_xor ..).symm⟩
  sep _ _ hxy := funext fun i =>
    (h i).sep _ _ fun g hg => hxy _ (pi_single h hg)

end IsCode
end OAI.NumberTheory.Langlands.Recording
