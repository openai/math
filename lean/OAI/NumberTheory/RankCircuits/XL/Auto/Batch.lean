module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Hecke

/-!
# Formal Hecke properties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable {X Y : Type*}
  [AddCommGroup X] [DistribMulAction GA X]
  [AddCommGroup Y] [DistribMulAction GA Y]
  {F : Type*} [FunLike F X Y] [AddMonoidHomClass F X Y]

namespace Batch

variable {q : Primes} (b : Batch q)

lemma act_zero : b.act (0 : X) = 0 := by simp [act_eq]

lemma act_add (x y : X) :
    b.act (x+y) = b.act x + b.act y := by simp [act_eq, Finset.sum_add_distrib]

lemma act_sub (x y : X) :
    b.act (x-y) = b.act x - b.act y := by simp [act_eq, smul_sub, Finset.sum_sub_distrib]

lemma act_neg (x : X) :
    b.act (-x) = -b.act x := by simp [act_eq]

lemma act_smul {R : Type*} [DistribSMul R X] [SMulCommClass GA R X]
    (r : R) (x : X) :
    b.act (r • x) = r • b.act x := by
  simp_rw [act_eq, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ r x

def actL (R : Type*) [Semiring R] [Module R X] [SMulCommClass GA R X] :
    Module.End R X where
  toFun := b.act
  map_add' := b.act_add
  map_smul' := b.act_smul

lemma act_sum {ι : Type*} (s : Finset ι) (f : ι → X) :
    b.act (∑ i ∈ s, f i) = ∑ i ∈ s, b.act (f i) :=
  map_sum (b.actL ℤ) f s


lemma map_local (f : F) (x : X)
    (hf : ∀ g, f (hereG q g • x) = hereG q g • f x) :
    f (b.act x) = b.act (f x) := by simp [act_eq, hf]

lemma map (f : F) (hf : ∀ (g : GA) t, f (g • t) = g • f t) (x : X) :
    f (b.act x) = b.act (f x) :=
  b.map_local f x (fun _ => hf ..)

lemma commute_shift (a : GA) (h : ∀ g, Commute a (hereG q g)) (x : X) :
    b.act (a • x) = a • b.act x := by
  rw [act_eq, act_eq, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_smul, ← mul_smul, (h _).eq]

lemma away {l : Primes} (n : q ≠ l) (g : Gq l) (x : X) :
    b.act (hereG l g • x) = hereG l g • b.act x :=
  b.commute_shift _ (fun _ => commute_hereG_ne n.symm ..) x

lemma commute {l : Primes} (c : Batch l) (n : q ≠ l) (x : X) :
    b.act (c.act x) = c.act (b.act x) := by
  simp_rw [c.act_eq, b.act_sum, b.away n]

end Batch

section

variable {p q : Primes} {U : Subgroup (Kq p)} {x : X} {n : ℕ}

lemma Stable.batch (h : Stable p U x) (ne : p ≠ q) (b : Batch q) :
    Stable p U (b.act x) := by
  rw [b.act_eq]
  exact Stable.sum fun _ _ => h.away ne _

lemma Centered.batch (h : Centered x) (b : Batch q) :
    Centered (b.act x) := by
  rw [b.act_eq]
  exact Centered.sum fun _ _ => h.shift _

lemma New.map_local (h : New p n x) (f : F)
    (hf : ∀ (g : Gq p) (t : X), f (hereG p g • t) = hereG p g • f t) :
    New p n (f x) where
  stable := h.stable.map_local f (fun _ _ => hf ..)
  left := by
    rw [Lower, ← Batch.map_local (hf := fun _ => hf ..), ← Lower, h.left, map_zero]
  right := by
    rw [Wq, ← hf, Lower, ← Batch.map_local (hf := fun _ => hf ..),
      ← Lower, ← Wq, h.right, map_zero]

lemma New.batch (h : New p n x) (ne : p ≠ q) (b : Batch q) :
    New p n (b.act x) :=
  h.map_local (b.actL ℤ) (b.away ne.symm)

end

section
variable (q : Primes)

@[simp] lemma Hec_zero : Hec q (0 : X) = 0 := (Hecke.batch q).act_zero

@[simp] lemma Hec_add (x y : X) :
    Hec q (x+y) = Hec q x + Hec q y := (Hecke.batch q).act_add x y

@[simp] lemma Hec_sub (x y : X) :
    Hec q (x-y) = Hec q x - Hec q y := (Hecke.batch q).act_sub x y

@[simp] lemma Hec_neg (x : X) : Hec q (-x) = - Hec q x := (Hecke.batch q).act_neg x

@[simp] lemma Hec_smul {R : Type*} [DistribSMul R X] [SMulCommClass GA R X]
    (r : R) (x : X) :
    Hec q (r • x) = r • Hec q x := (Hecke.batch q).act_smul r x

lemma Hec_sum {ι : Type*} (s : Finset ι) (f : ι → X) :
    Hec q (∑ i ∈ s, f i) = ∑ i ∈ s, Hec q (f i) :=
  (Hecke.batch q).act_sum s f

lemma map_Hec (f : F) (hf : ∀ (g : GA) (t : X), f (g • t) = g • f t) (x : X) :
    f (Hec q x) = Hec q (f x) :=
  (Hecke.batch q).map f hf x

lemma Hec_shift {g : GA} (h : evG q g = 1) (x : X) :
    Hec q (g • x) = g • Hec q x :=
  (Hecke.batch q).commute_shift _ (fun _ => commute_hereG _ (by rw [h]; exact Commute.one_left _)) x

variable {R : Type*} [Semiring R] [Module R X] [SMulCommClass GA R X]

variable (R) in
def HecL : Module.End R X := (Hecke.batch q).actL R

@[simp] lemma HecL_apply (x : X) :
    HecL q R x = Hec q x := rfl

variable {q} {p : Primes} {U : Subgroup (Kq p)} {L : Level} {x : X} {m : ℕ}

lemma Stable.Hec_away (h : Stable p U x) (ne : p ≠ q) :
    Stable p U (Hec q x) := h.batch ne (Hecke.batch q)

lemma New.Hec_away (h : New p m x) (ne : p ≠ q) :
    New p m (Hec q x) := h.batch ne (Hecke.batch q)

lemma Centered.Hec (h : Centered x) :
    Centered (Hec q x) := h.batch (Hecke.batch q)

end

section
variable (q : Primes)

@[simp] lemma Up_zero : Up q (0 : X) = 0 := (Hecke.upBatch q).act_zero

@[simp] lemma Up_add (x y : X) :
    Up q (x+y) = Up q x + Up q y := (Hecke.upBatch q).act_add x y

@[simp] lemma Up_sub (x y : X) :
    Up q (x-y) = Up q x - Up q y := (Hecke.upBatch q).act_sub x y

@[simp] lemma Up_neg (x : X) : Up q (-x) = - Up q x := (Hecke.upBatch q).act_neg x

@[simp] lemma Up_smul {R : Type*} [DistribSMul R X] [SMulCommClass GA R X]
    (r : R) (x : X) :
    Up q (r • x) = r • Up q x := (Hecke.upBatch q).act_smul r x

lemma Up_sum {ι : Type*} (s : Finset ι) (f : ι → X) :
    Up q (∑ i ∈ s, f i) = ∑ i ∈ s, Up q (f i) :=
  (Hecke.upBatch q).act_sum s f

lemma map_Up (f : F) (hf : ∀ (g : GA) (t : X), f (g • t) = g • f t) (x : X) :
    f (Up q x) = Up q (f x) :=
  (Hecke.upBatch q).map f hf x

lemma Up_shift {g : GA} (h : evG q g = 1) (x : X) :
    Up q (g • x) = g • Up q x :=
  (Hecke.upBatch q).commute_shift _ (fun _ => commute_hereG _ (by rw [h]; exact Commute.one_left _)) x

variable {R : Type*} [Semiring R] [Module R X] [SMulCommClass GA R X]

variable (R) in
def UpL : Module.End R X := (Hecke.upBatch q).actL R

@[simp] lemma UpL_apply (x : X) :
    UpL q R x = Up q x := rfl

variable {q} {p : Primes} {U : Subgroup (Kq p)} {L : Level} {x : X} {m : ℕ}

lemma Stable.Up_away (h : Stable p U x) (ne : p ≠ q) :
    Stable p U (Up q x) := h.batch ne (Hecke.upBatch q)

lemma New.Up_away (h : New p m x) (ne : p ≠ q) :
    New p m (Up q x) := h.batch ne (Hecke.upBatch q)

lemma Centered.Up (h : Centered x) :
    Centered (Up q x) := h.batch (Hecke.upBatch q)

end

section
variable (q : Primes) (n : ℕ)

@[simp] lemma Lower_zero : Lower q n (0 : X) = 0 := (Hecke.lowerBatch q n).act_zero

@[simp] lemma Lower_add (x y : X) :
    Lower q n (x+y) = Lower q n x + Lower q n y := (Hecke.lowerBatch q n).act_add x y

@[simp] lemma Lower_sub (x y : X) :
    Lower q n (x-y) = Lower q n x - Lower q n y := (Hecke.lowerBatch q n).act_sub x y

@[simp] lemma Lower_neg (x : X) : Lower q n (-x) = - Lower q n x := (Hecke.lowerBatch q n).act_neg x

@[simp] lemma Lower_smul {R : Type*} [DistribSMul R X] [SMulCommClass GA R X]
    (r : R) (x : X) :
    Lower q n (r • x) = r • Lower q n x := (Hecke.lowerBatch q n).act_smul r x

lemma Lower_sum {ι : Type*} (s : Finset ι) (f : ι → X) :
    Lower q n (∑ i ∈ s, f i) = ∑ i ∈ s, Lower q n (f i) :=
  (Hecke.lowerBatch q n).act_sum s f

lemma map_Lower (f : F) (hf : ∀ (g : GA) (t : X), f (g • t) = g • f t) (x : X) :
    f (Lower q n x) = Lower q n (f x) :=
  (Hecke.lowerBatch q n).map f hf x

lemma Lower_shift {g : GA} (h : evG q g = 1) (x : X) :
    Lower q n (g • x) = g • Lower q n x :=
  (Hecke.lowerBatch q n).commute_shift _ (fun _ => commute_hereG _ (by rw [h]; exact Commute.one_left _)) x

variable {R : Type*} [Semiring R] [Module R X] [SMulCommClass GA R X]

variable (R) in
def LowerL : Module.End R X := (Hecke.lowerBatch q n).actL R

@[simp] lemma LowerL_apply (x : X) :
    LowerL q n R x = Lower q n x := rfl

variable {q} {p : Primes} {U : Subgroup (Kq p)} {L : Level} {x : X} {m : ℕ}

lemma Stable.Lower_away (h : Stable p U x) (ne : p ≠ q) :
    Stable p U (Lower q n x) := h.batch ne (Hecke.lowerBatch q n)

lemma New.Lower_away (h : New p m x) (ne : p ≠ q) :
    New p m (Lower q n x) := h.batch ne (Hecke.lowerBatch q n)

lemma Centered.Lower (h : Centered x) :
    Centered (Lower q n x) := h.batch (Hecke.lowerBatch q n)

end

section

variable {q : Primes} {n : ℕ} {x y : X}

lemma New.zero : New q n (0 : X) :=
  ⟨Stable.zero, by simp, by simp⟩

lemma New.add (hx : New q n x) (hy : New q n y) : New q n (x + y) :=
  ⟨hx.stable.add hy.stable, by simp [hx.left,hy.left], by simp [hx.right,hy.right]⟩

lemma New.neg (h : New q n x) : New q n (-x) :=
  ⟨h.stable.neg, by simp [h.left], by simp [h.right]⟩

lemma New.sub (hx : New q n x) (hy : New q n y) : New q n (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

def newGroup (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
    (q : Primes) (n : ℕ) :
    AddSubgroup X where
  carrier := {x | New q n x}
  zero_mem' := New.zero
  add_mem' := New.add
  neg_mem' := New.neg

lemma New.sum {ι : Type*} {s : Finset ι} {f : ι → X}
    (h : ∀ i ∈ s, New q n (f i)) :
    New q n (∑ i ∈ s, f i) :=
  (newGroup X q n).sum_mem h

lemma New.fintype_sum {ι : Type*} [Fintype ι] {f : ι → X}
    (h : ∀ i, New q n (f i)) :
    New q n (∑ i, f i) :=
  New.sum (fun i _ => h i)

lemma New.smul {R : Type*} [DistribSMul R X] [SMulCommClass GA R X]
    (h : New q n x) (r : R) : New q n (r • x) :=
  ⟨h.stable.smul _, by simp [h.left], by rw [smul_comm _ r, Lower_smul,h.right,smul_zero]⟩

def newSpace (R : Type*) [Semiring R]
    (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
    [Module R X] [SMulCommClass GA R X]
    (q : Primes) (n : ℕ) :
    Submodule R X where
  carrier := {x | New q n x}
  zero_mem' := New.zero
  add_mem' := New.add
  smul_mem' r _ h := New.smul h r

lemma mem_newSpace (R : Type*) [Semiring R]
    [Module R X] [SMulCommClass GA R X] :
    x ∈ newSpace R X q n ↔ New q n x := Iff.rfl

end

lemma Hec_comm (p q : Primes) (x : X) : Hec p (Hec q x) = Hec q (Hec p x) := by
  rcases eq_or_ne p q with rfl|ne
  · rfl
  exact (Hecke.batch p).commute (Hecke.batch q) ne x

lemma Up_comm (p q : Primes) (x : X) : Up p (Up q x) = Up q (Up p x) := by
  rcases eq_or_ne p q with rfl|ne
  · rfl
  exact (Hecke.upBatch p).commute (Hecke.upBatch q) ne x

lemma Hec_Up {p q : Primes} (ne : p ≠ q) (x : X) :
    Hec p (Up q x) = Up q (Hec p x) :=
  (Hecke.batch p).commute (Hecke.upBatch q) ne x

lemma New.map {p : Primes} {n : ℕ} {x : X} (h : New p n x)
    (f : F) (hf : ∀ (g : GA) (t : X), f (g • t) = g • f t) :
    New p n (f x) := h.map_local _ (fun _ => hf _)

lemma New.shift {q : Primes} {n : ℕ} {x : X} (h : New q n x) {g : GA} (e : evG q g = 1) :
    New q n (g • x) :=
  h.map_local (DistribSMul.toAddMonoidHom X g) (by
    intro a t
    change g • hereG q a • t = hereG q a • g • t
    rw [← mul_smul, ← mul_smul]
    have c : Commute g (hereG q a) := commute_hereG _ (by rw [e]; exact Commute.one_left _)
    rw [c.eq])

lemma new_map_iff {p : Primes} {n : ℕ} {x : X}
    (f : F) (hf : ∀ (g : GA) (t : X), f (g • t) = g • f t)
    (hi : Function.Injective f) :
    New p n (f x) ↔ New p n x := by
  refine ⟨fun h => ⟨(stable_map_iff f hf hi).mp h.stable, hi ?_, hi ?_⟩, fun h => h.map _ hf⟩
  · rw [map_Lower _ _ f hf, h.left, map_zero]
  · rw [map_Lower _ _ f hf, hf, h.right, map_zero]

end OAI.NumberTheory.RankCircuits.XL.Auto
