module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Noncommutative series and truncated word algebras

Coordinates are indexed by words (lists) in an alphabet `α`. Multiplication uses
concatenation. There is a single type for both possibly infinite series `Words` and
series `TWords` truncated **after** length `n`; we package the cutoff as `b : Bound`.
No finiteness hypothesis on the alphabet here.

Scalar actions on coefficients lift to series. As with Pi types, avoid creating a
diamond on self-smul; e.g., don't install a scalar action of series on coefficients.

Function coercion takes coefficients, extended by zero on overly long words.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

/-- Length cutoff (inclusive). A dedicated type to avoid coercions. -/
inductive Bound where
  | fin (n : ℕ)
  | top
deriving DecidableEq

variable {α R S T : Type*} {b c : Bound} {m n : ℕ}

namespace Bound

def Allows (b : Bound) (n : ℕ) : Prop :=
  match b with
  | .fin m => n ≤ m
  | .top => True

instance : Decidable (b.Allows n) := by cases b <;> unfold Allows <;> infer_instance

@[simp] theorem fin_allows : (fin m).Allows n ↔ n ≤ m := Iff.rfl

@[simp] theorem top_allows : top.Allows n := trivial

theorem Allows.mono (h : b.Allows n) (hle : m ≤ n) : b.Allows m := by
  cases b
  · exact hle.trans h
  · trivial

@[simp] theorem allows_zero (b : Bound) : b.Allows 0 := by cases b <;> simp

instance : PartialOrder Bound where
  le b c := ∀ ⦃n⦄, b.Allows n → c.Allows n
  le_refl _ _ := id
  le_trans _ _ _ hf hg _ h := hg (hf h)
  le_antisymm b c h g := by
    cases b <;> cases c
    · rename_i m n
      exact congrArg fin (Nat.le_antisymm (@h m le_rfl) (@g n le_rfl))
    · rename_i m
      exact (Nat.not_succ_le_self m (@g (m+1) trivial)).elim
    · rename_i n
      exact (Nat.not_succ_le_self n (@h (n+1) trivial)).elim
    · rfl

@[simp] theorem le_top (b : Bound) : b ≤ top := fun _ _ => trivial

@[simp] theorem fin_le : fin n ≤ b ↔ b.Allows n :=
  ⟨fun h => @h n le_rfl, fun h _ hi => h.mono hi⟩

theorem Allows.of_le (h : b.Allows n) (hle : b ≤ c) : c.Allows n := hle h

end Bound

/-- A word satisfying a length cutoff. -/
@[ext]
structure BWord (α : Type*) (b : Bound) where
  val : List α
  isLe : b.Allows val.length
deriving DecidableEq

instance : CoeOut (BWord α b) (List α) := ⟨BWord.val⟩
instance : Inhabited (BWord α b) := ⟨⟨[], b.allows_zero⟩⟩

/-- A word of length at most n. -/
abbrev Word (α : Type*) (n : ℕ) := BWord α (.fin n)

@[simp] theorem BWord.allows_length (w : BWord α b) : b.Allows w.val.length := w.isLe

@[simp] theorem Word.length_le (w : Word α n) : w.val.length ≤ n := w.isLe

/-- Algebra of (possibly truncated) series of words. -/
structure Series (R : Type*) (α : Type*) (b : Bound) where
  ofFn ::
  coeff : BWord α b → R

/-- Noncommutative power series. -/
abbrev Words (R : Type*) (α : Type*) := Series R α .top

/-- Series truncated after length n. -/
abbrev TWords (R : Type*) (α : Type*) (n : ℕ) := Series R α (.fin n)

namespace Series

variable {l : List α}

def coeffEquiv : Series R α b ≃ (BWord α b → R) where
  toFun := coeff
  invFun := ofFn

theorem coeff_injective : Function.Injective (coeff : Series R α b → _) := coeffEquiv.injective

/-- Make series from function on all words, by truncation. -/
def of (f : List α → R) : Series R α b := ⟨fun w => f w⟩

section
variable [Zero R] (f : Series R α b)

def get (l : List α) : R := if h : b.Allows l.length then f.coeff ⟨l, h⟩ else 0

instance : CoeFun (Series R α b) (fun _ => List α → R) := ⟨get⟩

@[simp] theorem coeff_eq (w : BWord α b) : f.coeff w = f w :=
  by rw [get, dite_eq_left w.isLe]

theorem apply_long (hl : ¬ b.Allows l.length) : f l = 0 := dite_eq_right hl

@[ext] theorem ext {f g : Series R α b}
    (h : ∀ (l : List α), b.Allows l.length → f l = g l) : f = g :=
  coeff_injective <| funext fun w => by rw [coeff_eq, coeff_eq]; exact h _ w.isLe

@[simp] theorem of_apply (p : List α → R) (hl : b.Allows l.length) :
    (of p : Series R α b) l = p l := dite_eq_left hl

@[simp] theorem of_get : (of f : Series R α b) = f :=
  ext fun _ hl => of_apply _ hl

@[simp] theorem ofFn_apply (p : BWord α b → R) (w : BWord α b) :
    ofFn p w = p w := (coeff_eq _ w).symm

theorem get_injective : Function.Injective (get : Series R α b → _) :=
  fun _ _ h => ext fun _ _ => congrFun h _

end

/-! ## Additive structure -/

instance [Zero R] : Zero (Series R α b) := ⟨⟨0⟩⟩

instance [Zero R] : Inhabited (Series R α b) := ⟨0⟩

instance [Add R] : Add (Series R α b) := ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩

instance [Neg R] : Neg (Series R α b) := ⟨fun f => ⟨-f.coeff⟩⟩

instance [Sub R] : Sub (Series R α b) := ⟨fun f g => ⟨f.coeff - g.coeff⟩⟩

instance [SMul S R] : SMul S (Series R α b) := ⟨fun s f => ⟨s • f.coeff⟩⟩

instance [AddCommMonoid R] : AddCommMonoid (Series R α b) :=
  Function.Injective.addCommMonoid coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

instance [AddCommGroup R] : AddCommGroup (Series R α b) :=
  Function.Injective.addCommGroup coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [AddCommMonoid R] [Semiring S] [Module S R] : Module S (Series R α b) :=
  Function.Injective.module S (M := BWord α b → R)
    { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ => rfl }
    coeff_injective (fun _ _ => rfl)

instance [SMul S T] [SMul S R] [SMul T R] [IsScalarTower S T R] :
    IsScalarTower S T (Series R α b) where
  smul_assoc s t f := coeff_injective <| smul_assoc s t f.coeff

instance [SMul S R] [SMul T R] [SMulCommClass S T R] :
    SMulCommClass S T (Series R α b) where
  smul_comm s t f := coeff_injective <| smul_comm s t f.coeff

@[simp] theorem zero_apply [Zero R] (l : List α) : (0 : Series R α b) l = 0 := by
  unfold get; split <;> rfl

@[simp] theorem add_apply [AddZeroClass R] (f g : Series R α b) (l : List α) :
    (f + g) l = f l + g l := by
  unfold get; split
  · rfl
  · rw [add_zero]

@[simp] theorem neg_apply [AddGroup R] (f : Series R α b) (l : List α) :
    (-f) l = -f l := by
  unfold get; split
  · rfl
  · rw [neg_zero]

@[simp] theorem sub_apply [AddGroup R] (f g : Series R α b) (l : List α) :
    (f - g) l = f l - g l := by
  unfold get; split
  · rfl
  · rw [sub_zero]

@[simp] theorem smul_apply [Zero R] [SMulZeroClass S R] (s : S)
    (f : Series R α b) (l : List α) : (s • f) l = s • f l := by
  unfold get; split
  · rfl
  · rw [smul_zero]

@[simp] theorem sum_apply [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → Series R α b) (l : List α) :
    (∑ i ∈ s, f i) l = ∑ i ∈ s, f i l :=
  map_sum (⟨⟨fun f => f l, zero_apply l⟩, fun _ _ => add_apply _ _ _⟩ :
    Series R α b →+ R) f s

/-! ## Splittings of words -/

open scoped Classical in
/-- All pairs whose concatenation gives the specified word. -/
def splits (l : List α) : Finset (List α × List α) :=
  (Finset.range (l.length + 1)).image (fun i => (l.take i, l.drop i))

@[simp] theorem mem_splits {p : List α × List α} :
    p ∈ splits l ↔ p.1 ++ p.2 = l := by
  classical
  obtain ⟨x, y⟩ := p
  rw [splits, Finset.mem_image]
  constructor
  · rintro ⟨_, _, h⟩; cases h; simp
  · rintro rfl; exact ⟨x.length, by simp [Nat.lt_succ_iff], by simp⟩

@[simp] theorem splits_nil : splits ([] : List α) = {([], [])} := by
  classical
  simp [splits]

theorem split_lengths {p : List α × List α} (hp : p ∈ splits l) :
    p.1.length + p.2.length = l.length := by rw [← mem_splits.mp hp, List.length_append]

theorem allows_split (hl : b.Allows l.length)
    {p : List α × List α} (hp : p ∈ splits l) :
    b.Allows p.1.length ∧ b.Allows p.2.length := by
  rw [← split_lengths hp] at hl
  exact ⟨hl.mono (Nat.le_add_right ..), hl.mono (Nat.le_add_left ..)⟩

private theorem splits_injOn (l : List α) :
    Set.InjOn (fun i => (l.take i, l.drop i))
      (Finset.range (l.length + 1) : Set ℕ) := by
  intro i hi j hj h
  simpa only [List.length_take,
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] using
    congrArg (fun p => p.1.length) h

@[simp] theorem card_splits (l : List α) : (splits l).card = l.length + 1 := by
  classical
  rw [splits, Finset.card_image_of_injOn (splits_injOn l), Finset.card_range]

section
variable [AddCommMonoid R]

theorem sum_splits (l : List α) (f : List α × List α → R) :
    ∑ p ∈ splits l, f p = ∑ i ∈ Finset.range (l.length+1), f (l.take i, l.drop i) := by
  classical
  exact Finset.sum_image (splits_injOn l)

theorem sum_splits_cons (a : α) (l : List α) (f : List α × List α → R) :
    ∑ p ∈ splits (a::l), f p =
      f ([], a::l) + ∑ p ∈ splits l, f (a::p.1, p.2) := by
  rw [sum_splits, sum_splits, List.length_cons, Finset.sum_range_succ', add_comm]
  simp

theorem sum_splits_assoc (l : List α) (f : List α → List α → List α → R) :
    ∑ p ∈ splits l, ∑ q ∈ splits p.1, f q.1 q.2 p.2 =
      ∑ p ∈ splits l, ∑ q ∈ splits p.2, f p.1 q.1 q.2 := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [sum_splits_cons, splits_nil, Finset.sum_singleton, Finset.sum_add_distrib]
    rw [ih (fun x y z => f (a::x) y z), ← add_assoc]

end

/-! ## Multiplication -/

section
variable [Semiring R]

instance : Mul (Series R α b) :=
  ⟨fun f g => of fun l => ∑ p ∈ splits l, f p.1 * g p.2⟩

theorem mul_apply (f g : Series R α b) (hl : b.Allows l.length) :
    (f * g) l = ∑ p ∈ splits l, f p.1 * g p.2 :=
  of_apply _ hl

@[simp] theorem mul_apply_nil (f g : Series R α b) :
    (f * g) [] = f [] * g [] := by simp [mul_apply]

private theorem assoc (f g h : Series R α b) : f * g * h = f * (g * h) := by
  ext l hl
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  refine Eq.trans ?_ ((sum_splits_assoc l (fun x y z => f x * g y * h z)).trans ?_)
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).1, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).2, Finset.mul_sum]
    simp_rw [mul_assoc]

/-- Constant (scalar) series. -/
def const (r : R) : Series R α b :=
  of (fun l => match l with
    | [] => r
    | _ => 0)

@[simp] theorem const_apply_nil (r : R) : (const r : Series R α b) [] = r := by simp [const]

@[simp] theorem const_apply_cons (r : R) (a : α) (l : List α) :
    (const r : Series R α b) (a::l) = 0 := by
  by_cases h : b.Allows (a :: l).length
  · exact of_apply _ h
  · exact apply_long _ h

theorem const_apply (r : R) (l : List α) :
    (const r : Series R α b) l = if l = [] then r else 0 := by cases l <;> simp

@[simp] theorem const_mul_apply (r : R) (f : Series R α b) (l : List α) :
    (const r * f : Series R α b) l = r * f l := by
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h, Finset.sum_eq_single_of_mem ([], l) (by simp)]
    · simp
    · rintro ⟨_|_, q⟩ hp hne
      · simp only [mem_splits, List.nil_append] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h, apply_long _ h, mul_zero]

@[simp] theorem mul_const_apply (f : Series R α b) (r : R) (l : List α) :
    (f * const r : Series R α b) l = f l * r := by
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h, Finset.sum_eq_single_of_mem (l, []) (by simp)]
    · simp
    · rintro ⟨q, _|_⟩ hp hne
      · simp only [mem_splits, List.append_nil] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h, apply_long _ h, zero_mul]

instance : One (Series R α b) := ⟨const 1⟩

@[simp] theorem const_zero : const (0 : R) = (0 : Series R α b) := by ext l; simp [const_apply]

@[simp] theorem const_add (r s : R) :
    const (r+s) = (const r + const s : Series R α b) := by
  ext l
  cases l <;> simp

@[simp] theorem const_one : const (1 : R) = (1 : Series R α b) := rfl

@[simp] theorem const_mul (r s : R) :
    const (r*s) = (const r * const s : Series R α b) := by
  ext l
  cases l <;> simp

@[simp] theorem one_apply (l : List α) : (1 : Series R α b) l = if l = [] then 1 else 0 :=
  const_apply 1 l

instance : Semiring (Series R α b) where
  mul_assoc := by exact assoc
  one_mul f := by ext; rw [← const_one, const_mul_apply, one_mul]
  mul_one f := by ext; rw [← const_one, mul_const_apply, mul_one]
  zero_mul f := by ext l h; rw [mul_apply _ _ h]; simp
  mul_zero f := by ext l h; rw [mul_apply _ _ h]; simp
  left_distrib f g h := by
    ext l hl
    simp only [add_apply, mul_apply _ _ hl, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    ext l hl
    simp only [add_apply, mul_apply _ _ hl, add_mul, Finset.sum_add_distrib]
  natCast n := const n
  natCast_zero := by change const _ = _; simp
  natCast_succ n := by change const _ = const _ + _; simp

/-- Constant series. -/
def C : R →+* Series R α b where
  toFun := const
  map_add' := const_add
  map_zero' := const_zero
  map_mul' := const_mul
  map_one' := const_one

instance [CommSemiring S] [Algebra S R] : Algebra S (Series R α b) where
  algebraMap := C.comp (algebraMap S R)
  commutes' s f := by
    change (const _ * f : Series R α b) = f * const _
    ext; rw [const_mul_apply, mul_const_apply, Algebra.commutes]
  smul_def' s f := by
    change _ = (const _ * f : Series R α b)
    ext; rw [const_mul_apply, smul_apply, Algebra.smul_def]

theorem algebraMap_eq [CommSemiring S] [Algebra S R] (s : S) :
    algebraMap S (Series R α b) s = const (algebraMap S R s) := rfl

@[simp] theorem algebraMap_apply [CommSemiring S] [Algebra S R] (s : S) (l : List α) :
    algebraMap S (Series R α b) s l = if l = [] then algebraMap S R s else 0 :=
  const_apply _ _

@[simp] theorem natCast_apply (n : ℕ) (l : List α) :
    (n : Series R α b) l = if l = [] then (n : R) else 0 :=
  const_apply _ _

instance [Nontrivial R] : Nontrivial (Series R α b) :=
  ⟨0, 1, fun he => by simpa using congrArg (fun f => f []) he⟩

end

instance [Ring R] : Ring (Series R α b) where
  intCast n := const n
  intCast_ofNat n := by change const _ = _; rw [Int.cast_natCast]; rfl
  intCast_negSucc n := by
    change const _ = - const _
    ext l; cases l <;> simp

@[simp] theorem intCast_apply [Ring R] (n : ℤ) (l : List α) :
    (n : Series R α b) l = if l = [] then (n : R) else 0 :=
  const_apply _ _

section
variable [Semiring R]

@[simp] theorem ofNat_apply (n : ℕ) [n.AtLeastTwo] (l : List α) :
    (ofNat(n) : Series R α b) l = if l = [] then ofNat(n) else 0 :=
  natCast_apply n l

open scoped Classical in
/-- A word as a series (zero if too long). -/
def W (l : List α) : Series R α b := of (fun q => if l = q then 1 else 0)

@[simp] theorem W_apply [DecidableEq α] (l q : List α) :
    (W l : Series R α b) q = if l = q ∧ b.Allows q.length then 1 else 0 := by
  by_cases h : b.Allows q.length
  · rw [W, of_apply _ h]
    by_cases hl : l = q <;> simp [hl, h]
  · rw [apply_long _ h]; simp [h]

theorem W_long (hl : ¬ b.Allows l.length) : W l = (0 : Series R α b) := by
  classical
  ext q hq
  have hne : l ≠ q := by rintro rfl; contradiction
  simp [hne]

@[simp] theorem W_nil : W [] = (1 : Series R α b) := by
  classical
  ext q
  cases q <;> simp

@[simp] theorem W_mul_W (l q : List α) :
    (W l * W q : Series R α b) = W (l ++ q) := by
  classical
  ext s hs
  rw [mul_apply _ _ hs]
  calc
    _ = ∑ p ∈ splits s, if (l,q) = p then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1,h2⟩ := allows_split hs hp
      simp [h1, h2, Prod.ext_iff, and_comm, ← ite_and]
    _ = _ := by simp [hs]

/-- A single letter. -/
def X (a : α) : Series R α b := W [a]

theorem W_singleton (a : α) : (W [a] : Series R α b) = X a := rfl

@[simp] theorem X_apply [DecidableEq α] (a : α) (q : List α) :
    (X a : Series R α b) q = if [a] = q ∧ b.Allows q.length then 1 else 0 :=
  W_apply _ _

@[simp] theorem X_apply_nil (a : α) : (X a : Series R α b) [] = 0 := by
  classical
  simp

theorem W_cons (a : α) (l : List α) : W (a :: l) = (X a * W l : Series R α b) :=
  (W_mul_W [a] l).symm

@[simp] theorem prod_X (l : List α) :
    (l.map X).prod = (W l : Series R α b) := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons, List.prod_cons, ih, W_cons]

end

section
variable [CommSemiring R]

/-- Augmentation: take the constant term. -/
def aug : Series R α b →ₐ[R] R where
  toFun f := f []
  map_zero' := by simp
  map_one' := by simp
  map_add' := by simp
  map_mul' := by simp
  commutes' := by simp

theorem aug_apply (f : Series R α b) : aug f = f [] := rfl

@[simp] theorem aug_X (a : α) : aug (X a : Series R α b) = 0 := X_apply_nil _

@[simp] theorem aug_W (l : List α) :
    aug (W l : Series R α b) = if l = [] then 1 else 0 := by
  classical
  simp [aug_apply]

end

/-! ## Mapping coefficients -/

section
variable [Semiring R] [Semiring S] [Semiring T]

def map (φ : R →+* S) : Series R α b →+* Series S α b where
  toFun f := of (fun l => φ (f l))
  map_zero' := by ext _ h; simp [h]
  map_one' := by ext _ h; simp [h, apply_ite φ]
  map_add' _ _ := by ext _ h; simp [h]
  map_mul' f g := by
    ext _ h
    rw [of_apply _ h, mul_apply _ _ h, mul_apply _ _ h, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_mul, of_apply _ (allows_split h hp).1, of_apply _ (allows_split h hp).2]

@[simp] theorem map_apply (φ : R →+* S) (f : Series R α b) (l : List α) :
    map φ f l = φ (f l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => φ (f l)) h
  · rw [apply_long _ h, apply_long _ h, map_zero]

@[simp] theorem map_id (f : Series R α b) : map (.id R) f = f := by ext; simp

theorem map_map (ψ : S →+* T) (φ : R →+* S) (f : Series R α b) :
    map ψ (map φ f) = map (ψ.comp φ) f := by ext; simp

@[simp] theorem map_W (φ : R →+* S) (l : List α) :
    map φ (W l : Series R α b) = W l := by
  classical
  ext; simp [apply_ite φ]

@[simp] theorem map_X (φ : R →+* S) (a : α) :
    map φ (X a : Series R α b) = X a := map_W _ _

theorem map_smul_coeff (φ : R →+* S) (r : R) (f : Series R α b) :
    map φ (r • f) = φ r • map φ f := by ext; simp

@[simp] theorem map_const (φ : R →+* S) (r : R) :
    map φ (const r : Series R α b) = const (φ r) := by ext l; cases l <;> simp

theorem map_injective {φ : R →+* S} (h : Function.Injective φ) :
    Function.Injective (map φ : Series R α b → _) := by
  intro f g he
  ext l
  apply h
  rw [← map_apply, ← map_apply, he]

theorem map_surjective {φ : R →+* S} (h : Function.Surjective φ) :
    Function.Surjective (map φ : Series R α b → _) := by
  intro f
  choose g hg using fun l => h (f l)
  exact ⟨of g, ext fun l hl => by rw [map_apply, of_apply _ hl, hg]⟩

end

def mapₐ [CommSemiring T] [Semiring R] [Semiring S] [Algebra T R] [Algebra T S]
    (φ : R →ₐ[T] S) : Series R α b →ₐ[T] Series S α b where
  __ := map φ.toRingHom
  toFun := map φ.toRingHom
  commutes' t := by rw [algebraMap_eq, map_const, algebraMap_eq]; simp

@[simp] theorem mapₐ_apply [CommSemiring T] [Semiring R] [Semiring S]
    [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) (f : Series R α b) :
    mapₐ φ f = map φ.toRingHom f := rfl

@[simp] theorem aug_map [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : Series R α b) : aug (map φ f) = φ (aug f) := map_apply _ _ _

/-! ## Truncation -/

variable [CommSemiring R]

def trunc (h : b ≤ c) : Series R α c →ₐ[R] Series R α b where
  toFun f := of f
  map_zero' := by ext _ hl; simp [hl]
  map_one' := by ext _ hl; simp [hl]
  map_add' _ _ := by ext _ hl; simp [hl]
  commutes' _ := by ext _ hl; simp [hl]
  map_mul' _ _ := by
    ext _ hl
    rw [of_apply _ hl, mul_apply _ _ (hl.of_le h), mul_apply _ _ hl]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [of_apply _ (allows_split hl hp).1, of_apply _ (allows_split hl hp).2]

@[simp] theorem trunc_apply (h : b ≤ c) (f : Series R α c) (hl : b.Allows l.length) :
    trunc h f l = f l := of_apply _ hl

@[simp] theorem trunc_refl (f : Series R α b) : trunc (le_refl b) f = f := of_get _

@[simp] theorem trunc_trunc {d : Bound} (g : b ≤ c) (h : c ≤ d) (f : Series R α d) :
    trunc g (trunc h f) = trunc (le_trans g h) f := by
  ext _ hl; simp [hl, hl.of_le g]

@[simp] theorem trunc_of (h : b ≤ c) (f : List α → R) :
    trunc h (of f) = of f := by
  ext _ hl; simp [hl, hl.of_le h]

theorem trunc_surjective (h : b ≤ c) :
    Function.Surjective (trunc h : Series R α c → _) :=
  fun f => ⟨of f, by rw [trunc_of, of_get]⟩

@[simp] theorem trunc_W (h : b ≤ c) (l : List α) :
    trunc h (W l : Series R α c) = W l := trunc_of _ _

@[simp] theorem trunc_X (h : b ≤ c) (a : α) :
    trunc h (X a : Series R α c) = X a := trunc_W _ _

@[simp] theorem trunc_const (h : b ≤ c) (r : R) :
    trunc h (const r : Series R α c) = const r := trunc_of _ _

@[simp] theorem aug_trunc (h : b ≤ c) (f : Series R α c) :
    aug (trunc h f) = aug f := trunc_apply _ _ (by simp)

@[simp] theorem trunc_map [CommSemiring S] (h : b ≤ c) (φ : R →+* S)
    (f : Series R α c) : trunc h (map φ f) = map φ (trunc h f) := by
  ext _ hl; simp [hl]

theorem trunc_ext {f g : Series R α b}
    (h : ∀ n (hn : Bound.fin n ≤ b), trunc hn f = trunc hn g) : f = g := by
  ext l hl
  have hle := Bound.fin_le.mpr hl
  rw [← trunc_apply hle f (Bound.fin_allows.mpr le_rfl), h]
  exact trunc_apply _ _ le_rfl

/-- Assemble a series from compatible truncations. -/
def ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n) : Series R α b :=
  ofFn (fun w => f w.val.length (Bound.fin_le.mpr w.isLe) w.val)

theorem trunc_ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n)
    (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b),
      trunc g (f n h) = f m (g.trans h))
    (n : ℕ) (hn : Bound.fin n ≤ b) :
    trunc hn (ofTrunc f) = f n hn := by
  ext l hl
  have hle := Bound.fin_le.mpr hl
  rw [trunc_apply _ _ hl, get, dite_eq_left (hl.of_le hn)]
  change f l.length _ l = _
  rw [← hf _ _ hle hn]
  exact trunc_apply _ _ le_rfl

/-- Truncate a power series after length `n`. -/
abbrev cut (n : ℕ) : Words R α →ₐ[R] TWords R α n := trunc (Bound.le_top _)

theorem cut_ext {f g : Words R α} (h : ∀ n, cut n f = cut n g) : f = g :=
  trunc_ext fun n _ => h n

end Series

end OAI.NumberTheory.Transcendence.Curves
