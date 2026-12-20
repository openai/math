module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Fixed

/-!
# Linear structure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]


section

variable {q : Primes} {U : Subgroup (Kq q)} {x y : X}

lemma Stable.zero : Stable q U (0 : X) :=
  fun _ _ => smul_zero _

lemma Stable.add (hx : Stable q U x) (hy : Stable q U y) : Stable q U (x + y) :=
  fun _ hg => by rw [smul_add, hx _ hg, hy _ hg]

lemma Stable.neg (h : Stable q U x) : Stable q U (-x) :=
  fun _ hg => by rw [smul_neg, h _ hg]

lemma Stable.sub (hx : Stable q U x) (hy : Stable q U y) : Stable q U (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

def stableGroup (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
    (q : Primes) (U : Subgroup (Kq q)) :
    AddSubgroup X where
  carrier := {x | Stable q U x}
  zero_mem' := Stable.zero
  add_mem' := Stable.add
  neg_mem' := Stable.neg

lemma Stable.sum {ι : Type*} {s : Finset ι} {f : ι → X}
    (h : ∀ i ∈ s, Stable q U (f i)) :
    Stable q U (∑ i ∈ s, f i) :=
  (stableGroup X q U).sum_mem h

lemma Stable.fintype_sum {ι : Type*} [Fintype ι] {f : ι → X}
    (h : ∀ i, Stable q U (f i)) :
    Stable q U (∑ i, f i) :=
  Stable.sum (fun i _ => h i)

lemma Stable.smul {R : Type*} [SMul R X] [SMulCommClass GA R X]
    (h : Stable q U x) (r : R) : Stable q U (r • x) :=
  fun _ hg => by rw [smul_comm _ r, h _ hg]

def stableSpace (R : Type*) [Semiring R]
    (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
    [Module R X] [SMulCommClass GA R X]
    (q : Primes) (U : Subgroup (Kq q)) :
    Submodule R X where
  carrier := {x | Stable q U x}
  zero_mem' := Stable.zero
  add_mem' := Stable.add
  smul_mem' r _ h := Stable.smul h r

lemma mem_stableSpace (R : Type*) [Semiring R]
    [Module R X] [SMulCommClass GA R X] :
    x ∈ stableSpace R X q U ↔ Stable q U x := Iff.rfl

end

section

variable {x y : X}

lemma Centered.zero : Centered (0 : X) :=
  fun _ _ => smul_zero _

lemma Centered.add (hx : Centered x) (hy : Centered y) : Centered (x + y) :=
  fun _ hg => by rw [smul_add, hx _ hg, hy _ hg]

lemma Centered.neg (h : Centered x) : Centered (-x) :=
  fun _ hg => by rw [smul_neg, h _ hg]

lemma Centered.sub (hx : Centered x) (hy : Centered y) : Centered (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

def centeredGroup (X : Type*) [AddCommGroup X] [DistribMulAction GA X] :
    AddSubgroup X where
  carrier := {x | Centered x}
  zero_mem' := Centered.zero
  add_mem' := Centered.add
  neg_mem' := Centered.neg

lemma Centered.sum {ι : Type*} {s : Finset ι} {f : ι → X}
    (h : ∀ i ∈ s, Centered (f i)) :
    Centered (∑ i ∈ s, f i) :=
  (centeredGroup X).sum_mem h

lemma Centered.fintype_sum {ι : Type*} [Fintype ι] {f : ι → X}
    (h : ∀ i, Centered (f i)) :
    Centered (∑ i, f i) :=
  Centered.sum (fun i _ => h i)

lemma Centered.smul {R : Type*} [SMul R X] [SMulCommClass GA R X]
    (h : Centered x) (r : R) : Centered (r • x) :=
  fun _ hg => by rw [smul_comm _ r, h _ hg]

def centeredSpace (R : Type*) [Semiring R]
    (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
    [Module R X] [SMulCommClass GA R X] :
    Submodule R X where
  carrier := {x | Centered x}
  zero_mem' := Centered.zero
  add_mem' := Centered.add
  smul_mem' r _ h := Centered.smul h r

lemma mem_centeredSpace (R : Type*) [Semiring R]
    [Module R X] [SMulCommClass GA R X] :
    x ∈ centeredSpace R X ↔ Centered x := Iff.rfl

end

section

variable {L : Level} {x y : X}

lemma Fixed.zero : Fixed L (0 : X) :=
  fun _ => Stable.zero

lemma Fixed.add (hx : Fixed L x) (hy : Fixed L y) : Fixed L (x + y) :=
  fun q => (hx q).add (hy q)

lemma Fixed.neg (h : Fixed L x) : Fixed L (-x) :=
  fun q => (h q).neg

lemma Fixed.sub (hx : Fixed L x) (hy : Fixed L y) : Fixed L (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

def fixedGroup (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
    (L : Level) :
    AddSubgroup X where
  carrier := {x | Fixed L x}
  zero_mem' := Fixed.zero
  add_mem' := Fixed.add
  neg_mem' := Fixed.neg

lemma Fixed.sum {ι : Type*} {s : Finset ι} {f : ι → X}
    (h : ∀ i ∈ s, Fixed L (f i)) :
    Fixed L (∑ i ∈ s, f i) :=
  (fixedGroup X L).sum_mem h

lemma Fixed.fintype_sum {ι : Type*} [Fintype ι] {f : ι → X}
    (h : ∀ i, Fixed L (f i)) :
    Fixed L (∑ i, f i) :=
  Fixed.sum (fun i _ => h i)

lemma Fixed.smul {R : Type*} [SMul R X] [SMulCommClass GA R X]
    (h : Fixed L x) (r : R) : Fixed L (r • x) :=
  fun q => (h q).smul r

def fixedSpace (R : Type*) [Semiring R]
    (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
    [Module R X] [SMulCommClass GA R X]
    (L : Level) :
    Submodule R X where
  carrier := {x | Fixed L x}
  zero_mem' := Fixed.zero
  add_mem' := Fixed.add
  smul_mem' r _ h := Fixed.smul h r

lemma mem_fixedSpace (R : Type*) [Semiring R]
    [Module R X] [SMulCommClass GA R X] :
    x ∈ fixedSpace R X L ↔ Fixed L x := Iff.rfl

end

end OAI.NumberTheory.RankCircuits.XL.Auto
