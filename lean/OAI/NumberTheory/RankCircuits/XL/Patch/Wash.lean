module
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import OAI.NumberTheory.RankCircuits.XL.North.Prime

/-!
# Leading ties

Tiny language for *upper-complexity-only* toric degenerations of integral
coordinate algebras. We seek cancellations among products (=monomials;
the prime counts as an input). We mark variables with:
* primary mass (positive; the prime has assigned mass 6)
* color in ℤ^d (prime colorless).

Two products with the same mass and color should agree up to multiplication
by a unit scalar, modulo products with strictly higher mass (this condition
is `Ties`). We don't need "only if", nonvanishing, nor a canonical scalar.

Used by Gal for combinatorial computations on the local models; Patch
takes it from there, gluing and comparing entropy.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Wash

/-- A formal product, including occurrences of the prime (`none`). -/
abbrev Line (α : Type) := List (Option α)

structure Weight (α : Type) where
  val : α → ℕ
  pos : ∀ i, 0 < val i

structure Tone (α β : Type) extends Weight α where
  color : α → β → ℤ

variable (p : Nat.Primes) {α β : Type} (w : Weight α) (t : Tone α β)
variable {A : Type} [CommRing A] (f : α → A)

/-- Per-letter mass. -/
def Weight.weight (i : Option α) : ℕ := i.elim 6 w.val
/-- Mass of a monomial. -/
def Weight.mass (l : Line α) : ℕ := (l.map w.weight).sum

def Tone.paint (i : Option α) : β → ℤ := i.elim 0 t.color
def Tone.tail (l : Line α) : β → ℤ := (l.map t.paint).sum

def drop (i : Option α) : A := i.elim (p.val : A) f

def stain (l : Line α) : A := (l.map (drop p f)).prod

section
variable [Algebra ℤ_[p] A]

/-- Linear span of monomials of mass at least n. -/
noncomputable def Weight.deep (n : ℕ) : Submodule ℤ_[p] A :=
  Submodule.span ℤ_[p] {x | ∃ l, n ≤ w.mass l ∧ stain p f l = x}

/-- A tie up to units, at the mass level. Generates an equivalence relation
compatible with multiplication. -/
def Dye (l m : Line α) : Prop :=
  w.mass l = w.mass m ∧
  ∃ u : ℤ_[p]ˣ, stain p f l - (u : ℤ_[p]) • stain p f m ∈ w.deep p f (w.mass l + 1)

def Ties : Prop :=
  ∀ ⦃l m : Line α⦄, t.mass l = t.mass m → t.tail l = t.tail m → Dye p t.toWeight f l m
end

/-- For prime-free products, mass determined by color. -/
def Tone.Clear : Prop :=
  ∀ ⦃l m : Line α⦄, none ∉ l → none ∉ m → t.tail l = t.tail m → t.mass l = t.mass m

@[simp] theorem Weight.weight_none : w.weight none = 6 := rfl
@[simp] theorem Weight.weight_some (i) : w.weight (some i) = w.val i := rfl
@[simp] theorem Weight.mass_nil : w.mass [] = 0 := rfl
@[simp] theorem Weight.mass_cons (i l) : w.mass (i :: l) = w.weight i + w.mass l := rfl
@[simp] theorem Weight.mass_append (l m) :
    w.mass (l ++ m) = w.mass l + w.mass m := by
  simp [Weight.mass]
@[simp] theorem Weight.mass_replicate (n : ℕ) (i : Option α) :
    w.mass (List.replicate n i) = n * w.weight i := by
  simp [Weight.mass]
theorem Weight.mass_perm {l m : Line α} (h : List.Perm l m) : w.mass l = w.mass m :=
  (h.map _).sum_eq

@[simp] theorem Tone.paint_none : t.paint none = 0 := rfl
@[simp] theorem Tone.paint_some (i) : t.paint (some i) = t.color i := rfl
@[simp] theorem Tone.tail_nil : t.tail [] = 0 := rfl
@[simp] theorem Tone.tail_cons (i l) : t.tail (i :: l) = t.paint i + t.tail l := rfl
@[simp] theorem Tone.tail_append (l m) :
    t.tail (l ++ m) = t.tail l + t.tail m := by
  simp [Tone.tail]
@[simp] theorem Tone.tail_replicate (n : ℕ) (i : Option α) :
    t.tail (List.replicate n i) = n • t.paint i := by
  simp [Tone.tail]
theorem Tone.tail_perm {l m : Line α} (h : List.Perm l m) : t.tail l = t.tail m :=
  (h.map _).sum_eq

@[simp] theorem drop_none : drop p f none = (p.val : A) := rfl
@[simp] theorem drop_some (i) : drop p f (some i) = f i := rfl
@[simp] theorem stain_nil : stain p f [] = 1 := rfl
@[simp] theorem stain_cons (i l) : stain p f (i :: l) = drop p f i * stain p f l := rfl
@[simp] theorem stain_append (l m) :
    stain p f (l ++ m) = stain p f l * stain p f m := by
  simp [stain]
@[simp] theorem stain_replicate (n : ℕ) (i : Option α) :
    stain p f (List.replicate n i) = drop p f i ^ n := by
  simp [stain]
theorem stain_perm {l m : Line α} (h : List.Perm l m) : stain p f l = stain p f m :=
  (h.map _).prod_eq

namespace Weight

theorem weight_pos (i) : 0 < w.weight i := by
  cases i with
  | none => exact Nat.succ_pos 5
  | some i => exact w.pos i

theorem length_le_mass (l : Line α) : l.length ≤ w.mass l := by
  induction l with
  | nil => simp
  | cons i _ ih =>
    rw [List.length_cons, Nat.add_comm, mass_cons]
    exact Nat.add_le_add (w.weight_pos i) ih

variable [Algebra ℤ_[p] A]

theorem stain_mem_deep {n} {l : Line α} (h : n ≤ w.mass l) :
    stain p f l ∈ w.deep p f n :=
  Submodule.subset_span ⟨l, h, rfl⟩

theorem drop_mem_deep {n} {i : Option α} (h : n ≤ w.weight i) :
    drop p f i ∈ w.deep p f n := by
  simpa using w.stain_mem_deep p f (n := n) (l := [i]) (by simpa using h)

theorem var_mem_deep {n} {i : α} (h : n ≤ w.val i) : f i ∈ w.deep p f n :=
  w.drop_mem_deep p f (i := some i) h

theorem prime_mem_deep {n} (h : n ≤ 6) : (p.val : A) ∈ w.deep p f n :=
  w.drop_mem_deep p f (i := none) h

theorem one_mem_deep : (1 : A) ∈ w.deep p f 0 :=
  w.stain_mem_deep p f (l := []) (Nat.zero_le _)

variable {p w f}

theorem deep_le {n} {S : Submodule ℤ_[p] A}
    (h : ∀ l, n ≤ w.mass l → stain p f l ∈ S) :
    w.deep p f n ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

variable (p w f) in
theorem deep_anti : Antitone (w.deep p f) :=
  fun _ _ h => deep_le fun _ hl => w.stain_mem_deep p f (h.trans hl)

theorem deep_mul {n m} {x y : A} (hx : x ∈ w.deep p f n) (hy : y ∈ w.deep p f m) :
    x * y ∈ w.deep p f (n + m) := by
  let z := w.deep p f (n + m)
  change x ∈ z.comap (LinearMap.mulRight ℤ_[p] y)
  refine deep_le ?_ hx
  intro l hl
  change y ∈ z.comap (LinearMap.mulLeft ℤ_[p] (stain p f l))
  refine deep_le ?_ hy
  intro k hk
  change stain p f l * stain p f k ∈ w.deep p f (n + m)
  rw [← stain_append]
  exact w.stain_mem_deep p f (by rw [mass_append]; exact Nat.add_le_add hl hk)

theorem deep_mul_of_le {k n m} (hk : k ≤ n + m) {x y : A}
    (hx : x ∈ w.deep p f n) (hy : y ∈ w.deep p f m) :
    x * y ∈ w.deep p f k :=
  w.deep_anti p f hk (deep_mul hx hy)

theorem deep_pow {n} {x : A} (hx : x ∈ w.deep p f n) (m : ℕ) :
    x ^ m ∈ w.deep p f (n*m) := by
  induction m with
  | zero => rw [mul_zero, pow_zero]; exact w.one_mem_deep p f
  | succ m ih => rw [Nat.mul_succ, pow_succ]; exact deep_mul ih hx

variable (p w f)

theorem algebraMap_mem_deep (a : ℤ_[p]) : algebraMap ℤ_[p] A a ∈ w.deep p f 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (w.one_mem_deep p f)

theorem deep_zero :
    w.deep p f 0 = (Algebra.adjoin ℤ_[p] (Set.range f)).toSubmodule := by
  apply le_antisymm
  · refine deep_le fun l _ => ?_
    change stain p f l ∈ Algebra.adjoin ℤ_[p] (Set.range f)
    induction l with
    | nil => rw [stain_nil]; exact one_mem _
    | cons i l ih =>
      rw [stain_cons]
      refine mul_mem ?_ (ih (Nat.zero_le _))
      cases i with
      | none => rw [drop_none]; exact natCast_mem _ _
      | some i => exact Algebra.subset_adjoin ⟨i, rfl⟩
  intro x hx
  refine Algebra.adjoin_induction ?_
    (w.algebraMap_mem_deep p f) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => deep_mul) hx
  rintro _ ⟨_, rfl⟩
  exact w.var_mem_deep p f (Nat.zero_le _)

end Weight

namespace Dye
variable [Algebra ℤ_[p] A] {p w f} {l m k : Line α}

theorem of_eq (hm : w.mass l = w.mass m) (h : stain p f l = stain p f m) :
    Dye p w f l m :=
  ⟨hm, 1, by rw [Units.val_one, one_smul, h, sub_self]; exact zero_mem _⟩

@[refl] theorem refl (l) : Dye p w f l l := of_eq rfl rfl

theorem perm (h : List.Perm l m) : Dye p w f l m :=
  of_eq (w.mass_perm h) (stain_perm p f h)

@[symm] theorem symm (h : Dye p w f l m) : Dye p w f m l := by
  obtain ⟨h, u, hu⟩ := h
  refine ⟨h.symm, u⁻¹, ?_⟩
  have h' := neg_mem (Submodule.smul_mem _ (↑u⁻¹ : ℤ_[p]) hu)
  rwa [h, smul_sub, neg_sub, smul_smul, Units.inv_mul, one_smul] at h'

theorem trans (h : Dye p w f l m) (g : Dye p w f m k) : Dye p w f l k := by
  obtain ⟨h, u, hu⟩ := h
  obtain ⟨g, v, hv⟩ := g
  refine ⟨h.trans g, u*v, ?_⟩
  rw [← h] at hv
  have h' := add_mem hu (Submodule.smul_mem _ (u : ℤ_[p]) hv)
  rwa [smul_sub, sub_add_sub_cancel, smul_smul] at h'

instance : Trans (Dye p w f) (Dye p w f) (Dye p w f) := ⟨trans⟩

theorem append_right (h : Dye p w f l m) (k) :
    Dye p w f (l ++ k) (m ++ k) := by
  obtain ⟨h, u, hu⟩ := h
  refine ⟨by rw [w.mass_append, w.mass_append, h], u, ?_⟩
  rw [stain_append, stain_append, ← smul_mul_assoc, ← sub_mul, w.mass_append, add_right_comm]
  exact Weight.deep_mul hu (w.stain_mem_deep p f le_rfl)

theorem append_left (h : Dye p w f l m) (k) :
    Dye p w f (k ++ l) (k ++ m) :=
  (perm List.perm_append_comm).trans ((h.append_right _).trans (perm List.perm_append_comm))

theorem cons (h : Dye p w f l m) (i) : Dye p w f (i :: l) (i :: m) :=
  h.append_left [i]

theorem append {l' m'} (h : Dye p w f l m) (h' : Dye p w f l' m') :
    Dye p w f (l ++ l') (m ++ m') :=
  (h.append_right _).trans (h'.append_left _)
end Dye

end OAI.NumberTheory.RankCircuits.XL.Wash
