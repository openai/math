module

public import OAI.NumberTheory.Transcendence.Geo.Log.Weight
public import OAI.NumberTheory.Transcendence.Deep.Frob.Free

/-! # Classical expressions for log forms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-- Expression of degree i with at most m dlog factors,
over regular functions A and labels I. -/
inductive LogExpr (A I : Type) : ℤ → ℤ → Type
  | zero {i m} : LogExpr A I i m
  | add {i m} : LogExpr A I i m → LogExpr A I i m → LogExpr A I i m
  | one {m} : 0 ≤ m → LogExpr A I 0 m
  | coeff {i m} : A → LogExpr A I i m → LogExpr A I i m
  | dx {i m} : A → LogExpr A I (i-1) m → LogExpr A I i m
  | dlog {i m} : I → LogExpr A I (i-1) (m-1) → LogExpr A I i m

namespace LogExpr

variable {A I : Type} {R : Type} [CommRing R] {P : Prelog R} (D : Diff P)
variable (f : A → R) {i m n : ℤ}

/-- Evaluate an expression with given forms for each dlog-letter. -/
def eval (L : I → D.Forms) : {i m : ℤ} → LogExpr A I i m → D.Forms
  | _, _, zero => 0
  | _, _, add a b => eval L a + eval L b
  | _, _, one _ => 1
  | _, _, coeff a b => D.of (f a) * eval L b
  | _, _, dx a b => D.Dx (f a) * eval L b
  | _, _, dlog a b => L a * eval L b

variable (z : I → P.M)
abbrev value (a : LogExpr A I i m) := eval D f (D.Dlog ∘ z) a

lemma mem (a : LogExpr A I i m) : value D f z a ∈ D.cdga.deg i := by
  unfold value
  induction a with
  | zero => rw [eval]; exact zero_mem _
  | add _ _ h k => rw [eval]; exact add_mem h k
  | one => rw [eval]; exact D.cdga.one_mem
  | coeff _ _ h => rw [eval]; exact D.cdga.mul_mem_of_add_eq (by omega) (D.of_mem _) h
  | dx _ _ h => rw [eval]; exact D.cdga.mul_mem_of_add_eq (by omega) (D.Dx_mem _) h
  | dlog _ _ h => rw [eval]; exact D.cdga.mul_mem_of_add_eq (by omega) (D.Dlog_mem _) h

lemma weight (a : LogExpr A I i m) : D.Weight m (value D f z a) := by
  unfold value
  induction a with
  | zero => rw [eval]; exact .zero
  | add _ _ h k => rw [eval]; exact h.add k
  | one h => rw [eval]; exact .one h
  | coeff _ _ h => rw [eval]; exact .of_mul _ h
  | dx _ _ h => rw [eval]; exact .Dx_mul _ h
  | dlog _ _ h => rw [eval]; exact .Dlog_mul _ h

private def has (i m : ℤ) (x : D.Forms) : Prop :=
  ∃ a : LogExpr A I i m, value D f z a = x

private lemma has_zero : has D f z i m 0 := ⟨zero, by rw [value, eval]⟩

variable {D f z} {x y : D.Forms}

private lemma has_add (h : has D f z i m x) (k : has D f z i m y) :
    has D f z i m (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨add a b, by unfold value; rw [eval]⟩

variable (hf : Function.Surjective f)
include hf

private lemma has_coeff (r : R) (h : has D f z i m x) :
    has D f z i m (D.of r * x) := by
  obtain ⟨a,rfl⟩ := hf r
  obtain ⟨b,rfl⟩ := h
  exact ⟨coeff a b, by unfold value; rw [eval]⟩

private lemma has_dx (r : R) (h : has D f z (i-1) m x) :
    has D f z i m (D.Dx r * x) := by
  obtain ⟨a,rfl⟩ := hf r
  obtain ⟨b,rfl⟩ := h
  exact ⟨dx a b, by unfold value; rw [eval]⟩

variable (hp : P.IsLog) (hz : P.IsFreeChart z)
include hp hz

open Prelog

private lemma has_dlog (r : P.M)
    (h : has D f z (i-1) (m-1) x) (k : has D f z (i-1) m x) :
    has D f z i m (D.Dlog r * x) := by
  obtain ⟨n,u,rfl⟩ := hz.strict.surj hp r
  rw [D.Dlog_mul, add_mul]
  apply has_add
  · induction n using FreeM.induction with
    | one => rw [map_one, show D.Dlog 1 = 0 from by simp, zero_mul]; apply has_zero
    | gen a =>
      obtain ⟨b,rfl⟩ := h
      exact ⟨dlog a b, by unfold value; rw [eval, freeChart_gen]; rfl⟩
    | mul _ _ h k => rw [map_mul, D.Dlog_mul, add_mul]; exact has_add h k
  · have e : D.of u⁻¹.val * (D.Dx (P.α (hp.unit u)) * x) = D.Dlog (hp.unit u) * x := by
      rw [D.Dx_α, ← mul_assoc, ← mul_assoc, ← map_mul]; simp
    rw [← e]
    exact has_coeff hf _ (has_dx hf _ k)

private lemma has_proj (h : D.Weight m x) (le : m ≤ n) :
    has D f z i n (D.graded.proj i x) := by
  induction h generalizing i n with
  | zero => rw [map_zero]; apply has_zero
  | add _ _ a b => rw [map_add]; exact has_add (a le) (b le)
  | one h =>
    rw [D.graded.proj_single D.cdga.one_mem]
    split
    · subst i; exact ⟨one (h.trans le), by rw [value, eval]⟩
    · apply has_zero
  | of_mul a _ ih =>
    rw [show i = 0+i by omega, D.graded.proj_mul_left (D.of_mem a), zero_add]
    exact has_coeff hf _ (ih le)
  | Dx_mul a _ ih =>
    nth_rw 2 [show i = 1+(i-1) by omega]
    rw [D.graded.proj_mul_left (D.Dx_mem a)]
    exact has_dx hf _ (ih le)
  | Dlog_mul a _ ih =>
    nth_rw 2 [show i = 1+(i-1) by omega]
    rw [D.graded.proj_mul_left (D.Dlog_mem a)]
    exact has_dlog hf hp hz a (ih (by omega)) (ih (by omega))

theorem exists_value (h : D.Weight m x) (hi : x ∈ D.cdga.deg i) :
    ∃ a : LogExpr A I i m, value D f z a = x := by
  have l := has_proj (i := i) hf hp hz h le_rfl
  rwa [D.graded.proj_single hi, ite_eq_left rfl] at l

end LogExpr
end OAI.NumberTheory.Transcendence
