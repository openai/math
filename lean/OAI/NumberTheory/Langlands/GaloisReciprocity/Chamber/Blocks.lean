module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Digit
public import OAI.NumberTheory.Langlands.ResRing

/-!
# Residue-marker digit blocks

Choose arbitrary representatives of prefixes. Read each block by
subtracting the representative of the prefix, dividing by that power
of the uniformizer block, and reducing.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Blocks

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

local notation "π" => uniformizerInt K
local notation "O" => integers K
local notation "red" => integers.reduce K

def lift {n} (x : ResRing K n) : O :=
  (integers.reduce_surjective _ _ x).choose

omit [LocalFld K] in
lemma lift_eq {n} (x : ResRing K n) : red n (lift x) = x :=
  (integers.reduce_surjective _ _ x).choose_spec

lemma red_eq {n} {x y : O} : red n x = red n y ↔ π ^ n ∣ x - y := by
  refine Ideal.Quotient.eq.trans ?_
  rw [(uniformizerInt_irreducible K).maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

def block (n : ℕ) (x : O) : O :=
  (red_eq.mp (lift_eq (red n x)).symm).choose

lemma block_eq (n : ℕ) (x : O) : x - lift (red n x) = π ^ n * block n x :=
  (red_eq.mp (lift_eq (red n x)).symm).choose_spec

lemma block_sub {n} {x y : O} (h : π ^ n ∣ x - y) :
    π ^ n * (block n x - block n y) = x - y := by
  rw [mul_sub, ← block_eq, ← block_eq, red_eq.mpr h, sub_sub_sub_cancel_right]


def read (k j : ℕ) (x : O) : ResRing K k :=
  red k (block (k*j) x) - red k (block (k*j) 0)

lemma read_sub (k j) (x y : O) :
    read k j x - read k j y = red k (block (k*j) x - block (k*j) y) := by
  simp [read]

lemma read_first (k) (x : O) : read k 0 x = red k x := by
  have h := block_sub (show π ^ (k*0) ∣ x - 0 by simp)
  simpa [read] using congrArg (red k) h

lemma read_eq {k j} {x y : O} (h : π ^ (k*j) ∣ x - y) :
    read k j x = read k j y ↔ π ^ (k*(j+1)) ∣ x - y := by
  rw [read, read, sub_left_inj, red_eq, ← block_sub h, Nat.mul_succ, pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ (uniformizerInt_irreducible K).ne_zero)]

lemma dvd {k n} {x y : O} (h : ∀ j < n, read k j x = read k j y) :
    π ^ (k*n) ∣ x - y := by
  induction n with
  | zero => simp
  | succ n ih =>
    exact (read_eq (ih fun _ hj => h _ (by omega))).mp (h _ (by omega))


lemma linear {ι : Type} [Fintype ι] {k j} {x y : ι → O}
    (h : ∀ i, π ^ (k*j) ∣ x i - y i) (v : ι → O) :
    read k j (v ⬝ᵥ x) - read k j (v ⬝ᵥ y) =
      (red k ∘ v) ⬝ᵥ (fun i => read k j (x i) - read k j (y i)) := by
  have e : π ^ (k*j) * (∑ i, v i * (block (k*j) (x i) - block (k*j) (y i))) =
      v ⬝ᵥ x - v ⬝ᵥ y := by
    rw [← dotProduct_sub, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, block_sub (h i)]
    rfl
  have z := mul_left_cancel₀ (pow_ne_zero _ (uniformizerInt_irreducible K).ne_zero)
    ((block_sub ⟨_,e.symm⟩).trans e.symm)
  simp only [read_sub,z,map_sum,map_mul]
  rfl

variable (K) (k D : ℕ)

def enc (x : ResRing K (k*D)) (j : Fin D) :=
  read k j (lift x)

lemma enc_red (x : O) (j : Fin D) : enc K k D (red _ x) j = read k j x := by
  have h (l : ℕ) (hl : l ≤ D) : π^(k*l) ∣ lift (red (k*D) x) - x :=
    (pow_dvd_pow _ (Nat.mul_le_mul_left _ hl)).trans (red_eq.mp (lift_eq _))
  exact (read_eq (h _ j.isLt.le)).mpr (h _ j.isLt)


lemma bijective : Function.Bijective (enc K k D) := by
  rw [Nat.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    rw [← lift_eq x, ← lift_eq y, red_eq]
    exact dvd (fun l hl => congrFun h ⟨l,hl⟩)
  · simp [Nat.card_fun, ResRing.card,pow_mul]

def shrink (h : 0 < D) : ResRing K (k*D) →+* ResRing K k :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right _ h))

/-- Residue marker digit pack. -/
def pack (hD : 0 < D) : DigitPack (ResRing K k) where
  S := ResRing K (k*D)
  D := D
  pos := hD
  «red» := shrink K k D hD
  enc := Equiv.ofBijective _ (bijective K k D)
  enc_zero := by
    ext j
    simpa [read] using enc_red K k D 0 j
  red_eq x := by
    obtain ⟨x,rfl⟩ := integers.reduce_surjective _ _ x
    change red k x = enc K k D (red _ x) ⟨0,hD⟩
    rw [enc_red,Fin.val_mk,read_first]
  linear {ι} _ x y v j h := by
    have liftAll (a : ι → ResRing K (k*D)) : ∃ b, a = red _ ∘ b :=
      ⟨lift ∘ a, funext fun _ => (lift_eq _).symm⟩
    obtain ⟨x,rfl⟩ := liftAll x
    obtain ⟨y,rfl⟩ := liftAll y
    obtain ⟨v,rfl⟩ := liftAll v
    simp only [Equiv.ofBijective_apply, Function.comp_apply, enc_red] at h ⊢
    have eq (w : ι → O) : (red (k*D) ∘ v) ⬝ᵥ (red _ ∘ w) = red _ (v ⬝ᵥ w) := by
      simp [dotProduct]
    rw [eq,eq, enc_red, enc_red]

    exact linear (fun i => dvd fun l hl => h i ⟨l,hl.trans j.isLt⟩ hl) v

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Blocks
