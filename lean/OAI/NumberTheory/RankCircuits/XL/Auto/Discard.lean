module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Localized

/-!
# A complement to tail localization

A discarded element is one which, using primes in any specified cofinite set,
can be killed by a product of operators of the form
`1 - (Hec q - t q)^n` for positive n. Such products are injective on vectors
nil at the relevant primes, so the two submodules are disjoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology
variable (p : Primes) (t : Primes → ℤ_[p])
variable {X Y : Type*}
  [AddCommGroup X] [DistribMulAction GA X] [Module ℤ_[p] X] [SMulCommClass GA ℤ_[p] X]
  [AddCommGroup Y] [DistribMulAction GA Y] [Module ℤ_[p] Y] [SMulCommClass GA ℤ_[p] Y]


def cutOp (q : Primes) (n : ℕ) : Module.End ℤ_[p] X :=
  1 - deviation p t q ^ n

lemma cutOp_apply (q : Primes) (n : ℕ) (x : X) :
    cutOp p t q n x = x - (deviation p t q ^ n) x := rfl

lemma cutOp_hec (q : Primes) (n : ℕ) (l : Primes) (x : X) :
    cutOp p t q n (Hec l x) = Hec l (cutOp p t q n x) := by
  rw [cutOp_apply,cutOp_apply,Hec_sub]
  exact congrArg _ (map_deviation_pow t (HecL l ℤ_[p]) (Hec_comm l q) n x).symm

/-- Killed by a product of cut ops. -/
inductive Burns (S : Set Primes) : X → Prop
  | zero : Burns S 0
  | next (x : X) (q : Primes) (h : q ∈ S) (n : ℕ) (hn : 0 < n) :
      Burns S (cutOp p t q n x) → Burns S x

/-- Discarded at the given system of eigenvalues. -/
def Discard (x : X) : Prop :=
  ∀ S ∈ cofinite, Burns p t S x

variable {p t} {q : Primes} {S : Set Primes} {x y : X}

lemma Burns.mono (h : Burns p t S x) {T : Set Primes} (m : S ⊆ T) :
    Burns p t T x := by
  induction h with
  | zero => exact .zero
  | next x q h n hn _ i => exact .next x q (m h) n hn i

section
variable {F : Type*} [FunLike F X Y] [LinearMapClass F ℤ_[p] X Y]

lemma Burns.map (h : Burns p t S x)
    (f : F) (m : ∀ q ∈ S, ∀ x, f (Hec q x) = Hec q (f x)) :
    Burns p t S (f x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | next x q h n hn _ i =>
    apply Burns.next _ q h n hn
    rwa [cutOp_apply,← map_deviation_pow t f (m q h), ← map_sub]

lemma Discard.map_tail (h : Discard p t x)
    (f : F) (m : ∀ᶠ q in cofinite, ∀ x, f (Hec q x) = Hec q (f x)) :
    Discard p t (f x) :=
  fun _ s =>
    ((h _ (inter_mem s m)).map f (fun _ w => w.2)).mono Set.inter_subset_left

lemma Discard.map (h : Discard p t x)
    (f : F) (m : ∀ (g : GA) x, f (g • x) = g • f x) :
    Discard p t (f x) :=
  h.map_tail f (Eventually.of_forall fun _ => map_Hec _ f m)

end

lemma Burns.add (h : Burns p t S x) (k : Burns p t S y) :
    Burns p t S (x+y) := by
  induction h generalizing y with
  | zero => simpa
  | next x q h n hn _ i =>
    apply Burns.next _ q h n hn
    rw [map_add]
    exact i (k.map _ fun l _ => cutOp_hec p t q n l)

lemma Discard.zero : Discard p t (0 : X) := fun _ _ => .zero

lemma Discard.add (h : Discard p t x) (k : Discard p t y) : Discard p t (x+y) :=
  fun S s => (h S s).add (k S s)

lemma Discard.smul (h : Discard p t x) (a : ℤ_[p]) : Discard p t (a • x) :=
  h.map (a • LinearMap.id) (fun g y => (smul_comm g a y).symm)

lemma Discard.neg (h : Discard p t x) : Discard p t (-x) := by simpa using h.smul (-1)

lemma Discard.sub (h : Discard p t x) (k : Discard p t y) : Discard p t (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

variable (t) in
lemma Sph.cut (h : Sph q x) (l : Primes) (n : ℕ) :
    Sph q (cutOp p t l n x) := by
  rw [cutOp_apply]
  apply h.sub
  induction n with
  | zero => simpa
  | succ n i =>
    rw [pow_succ',Module.End.mul_apply,deviation_apply]
    rcases eq_or_ne q l with rfl|ne
    · exact (Sph.hec i).sub (i.smul _)
    · exact (i.Hec_away ne).sub (i.smul _)

lemma Burns.shift (h : Burns p t S x) (s : ∀ q ∈ S, Sph q x)
    (g : GA) (m : ∀ q ∈ S, evG q g ∈ integral q) :
    Burns p t S (g • x) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | next x q h n hn _ i =>
    apply Burns.next _ q h n hn
    rw [cutOp_apply, ← (s q h).shift_deviation_pow _ n g (m q h), ← smul_sub]
    exact i fun q h => (s q h).cut _ _ _

lemma Discard.shift [AdSmooth X] (h : Discard p t x) (g : GA) :
    Discard p t (g • x) :=
  fun _ s =>
    ((h _ (inter_mem s (inter_mem (eventually_sph x) g.eventually_integral))).shift
      (fun _ h => h.2.1) g (fun _ h => h.2.2)).mono Set.inter_subset_left

lemma nilAt.cut (h : nilAt p t q x) (l : Primes) (n : ℕ) :
    nilAt p t q (cutOp p t l n x) :=
  h.map _ (cutOp_hec p t l n q)

lemma nilAt.cut_zero (h : nilAt p t q x) {n : ℕ} (hn : 0 < n)
    (e : cutOp p t q n x = 0) : x = 0 := by
  let D : Module.End ℤ_[p] X := deviation p t q
  have z : (D ^ n) x = x := (sub_eq_zero.mp e).symm
  obtain ⟨k,hk⟩ := h
  have b (r : ℕ) : (D ^ (r*n)) x = x := by
    induction r with
    | zero => simp
    | succ r i => rw [Nat.succ_mul, pow_add, Module.End.mul_apply,z,i]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' (Nat.le_mul_of_pos_right k hn)
  change (D ^ k) x = 0 at hk
  rw [← b k,hm,pow_add,Module.End.mul_apply,hk,map_zero]

lemma Burns.disjoint (h : Burns p t S x) (m : ∀ q ∈ S, nilAt p t q x) : x = 0 := by
  induction h with
  | zero => rfl
  | next x q h n hn _ i =>
    exact (m q h).cut_zero hn (i fun l ml => (m l ml).cut _ _)

lemma Discard.disjoint (h : Discard p t x) (m : Localized p t x) : x = 0 :=
  (h _ m).disjoint fun _ => id

variable {z : X}

lemma Localized.unique_of_discard
    (yL : Localized p t y) (yD : Discard p t (x-y))
    (zL : Localized p t z) (zD : Discard p t (x-z)) : y = z := by
  have h := zD.sub yD
  rw [sub_sub_sub_cancel_left] at h
  exact sub_eq_zero.mp (h.disjoint (yL.sub zL))

end OAI.NumberTheory.RankCircuits.XL.Auto
