module
public import OAI.NumberTheory.ShaFiniteness.Initial.Represent
public import OAI.NumberTheory.ShaFiniteness.Initial.Setup
public import OAI.NumberTheory.ShaFiniteness.FS.Branch
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest
public import OAI.NumberTheory.ShaFiniteness.Op.Rat

/-!
# Sending operators to the initial station
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Setup
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

open Classical

variable (u : Setup)

@[internal] def send (A : u.d.R) : u.params.mat :=
  ★[m := u.h.move](Represent.send m A)

@[simp] theorem send_zero : u.send 0 = 0 := by
  standardize; exact Represent.send_zero _

theorem send_add (A B : u.d.R) : u.send (A+B) = u.send A + u.send B := by
  standardize; exact Represent.send_add ..

theorem send_neg (A : u.d.R) : u.send (-A) = -u.send A := by
  have h := u.send_add (-A) A
  rw [neg_add_cancel, u.send_zero] at h
  standardize with h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem send_scalar (x : Hy u.d.K) :
    u.send (Op.scalar x) = u.params.scalar ★(x) := by
  have e := u.h.move_one
  standardize with e
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b <;> simp [Matrix.one_apply, h, e]

@[simp] theorem send_one : u.send 1 = 1 := by
  rw [← Op.scalar_one, send_scalar]
  standardize; simp

theorem send_pow (p : Nat.Primes) (d : ℝ) :
    u.send (u.d.pow p d) = u.params.powMat (std p) (qExponent u.d.n p d) := by
  unfold Script.pow Op.qpow qScalar
  rw [send_scalar]
  standardize; rfl

theorem standard_of_mem {X : Type} {s : Set X} (hs : s.Finite) {x : Hy X} (h : ★(x ∈ s)) :
    ∃ y : X, x = std y := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact False.elim (by standardize with h; exact h)
  | @insert y s _ _ ih =>
    have : x = std y ∨ ★(x ∈ s) := by standardize with h; exact h
    exact this.elim (fun e => ⟨_,e⟩) ih

private theorem send_mul_aux {S I G K : Type} [Field K] (m : G → Equiv.Perm I)
    [Group G] [Finite I] [Fintype S] (A B : Matrix S S (MonoidAlgebra K G))
    (hm : ∀ i j k, ∀ g ∈ (A i k).coeff.support, ∀ h ∈ (B k j).coeff.support,
      m (g*h) = m g * m h) :
    letI := Fintype.ofFinite (I × S)
    Represent.send m (A*B) = Represent.send m A * Represent.send m B := by
  let := Fintype.ofFinite I
  change _ = _
  rw [Subsingleton.elim (Fintype.ofFinite (I × S)) (inferInstance : Fintype (I × S))]
  exact Represent.send_mul _ _ _ hm

theorem send_mul {A B : u.d.R} (hA : A.FiniteSupport) (hB : B.FiniteSupport) :
    u.send (A*B) = u.send A * u.send B := by
  obtain ⟨s,hs,a⟩ := hA
  obtain ⟨t,ht,b⟩ := hB
  have mul : ∀ g h : Hy Gate, ★(g ∈ s) → ★(h ∈ t) →
      u.h.move ★(g*h) = u.h.move g * u.h.move h := by
    intro g h hg hh
    obtain ⟨g,rfl⟩ := standard_of_mem hs hg
    obtain ⟨h,rfl⟩ := standard_of_mem ht hh
    have k := u.h.move_mul g h
    standardize with k; exact k
  have f : HFinite u.h.I := inferInstance
  standardize with a b mul f
  refine send_mul_aux _ _ _ ?_
  exact fun i j k g hg h hh => mul g h (a _ _ _ (Finsupp.mem_support_iff.mp hg))
    (b _ _ _ (Finsupp.mem_support_iff.mp hh))

theorem send_ok {A : u.d.R} (h : A.Integral) : u.params.OK (u.send A) := by
  standardize with h; exact Represent.send_ok _ _ h

@[internal] def At {p : Nat.Primes} (v : FinEmb u.d.K p) (M : u.params.mat) :=
  ★(∀ i j, ‖v (M i j)‖ ≤ 1)

theorem send_at {A : u.d.R} {p : Nat.Primes} {v : FinEmb u.d.K p} (h : A.IntegralAt v) :
    u.At v (u.send A) := by
  standardize with h; exact Represent.send_local _ _ _ h

theorem std_fin (p : Nat.Primes) (v : u.params.k.fin (std p)) :
    ∃ w : FinEmb u.d.K p, v = fin u.d p w := by
  let x : Hy (FinEmb u.d.K p) := ★(v)
  obtain ⟨w,e⟩ := standard_of_mem Set.finite_univ (x := x) (by standardize; trivial)
  refine ⟨w, ?_⟩
  dsimp [x] at e; standardize with e; exact e

theorem send_integralAt {A : u.d.R} {p : Nat.Primes}
    (h : ∀ v : FinEmb u.d.K p, A.IntegralAt v) :
    NF.IntegralAt u.params.k (std p) (u.send A) := by
  have k : ∀ v : u.params.k.fin (std p), ★[M := u.send A](∀ i j, ‖v (M i j)‖ ≤ 1) := by
    intro v
    obtain ⟨w,rfl⟩ := u.std_fin p v
    have a := u.send_at (h w)
    standardize with a; exact a
  standardize with k; exact k

theorem send_gate (g : Gate) :
    u.send (Op.gate g) = (★[m := u.h.move](Matrix.of fun i j =>
      if i.1 = m g j.1 ∧ i.2 = j.2 then 1 else 0) : u.params.mat) := by
  standardize
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b <;> simp [h]

theorem send_pure {A : u.d.R} (h : A.Pure) :
    u.send A = (★[M := A.matrix](Matrix.of fun i j => if i.1 = j.1 then M i.2 j.2 else 0) : u.params.mat) := by
  have e : Op.ofMatrix A.matrix = A := h.ofMatrix_matrix
  have one := u.h.move_one
  standardize with e one
  conv_lhs => rw [←e]
  ext
  simp [one]

theorem send_mask (f : IPred u.d.S) :
    u.send (Op.mask f) = (★(Matrix.diagonal (fun i => if f i.2 then 1 else 0)) : u.params.mat) := by
  rw [u.send_pure (Op.pure_mask f)]
  standardize
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.of_apply, Matrix.map_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h : i = j <;> simp only [h]
  all_goals split_ifs <;> simp_all

end OAI.NumberTheory.ShaFiniteness.Init.Setup
