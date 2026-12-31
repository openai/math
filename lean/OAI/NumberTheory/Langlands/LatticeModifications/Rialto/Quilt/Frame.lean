module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Basic

/-!
# Frames for a proof of Quillen–Suslin

Here modules are represented by idempotents. A frame to denominator f is
a pair of rectangular matrices, composing to multiplication by f.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt

open Matrix

variable {R : Type} [CommRing R] {I J : Type} [Fintype I] [Fintype J]

def Framed (E : Matrix I I R) (f : R) (r : ℕ) : Prop :=
  ∃ (U : Matrix I (Fin r) R) (V : Matrix (Fin r) I R),
    U * V = f • E ∧ V * U = f • 1

def FreeMat (E : Matrix I I R) : Prop := ∃ r, Framed E 1 r

def QuiltRing (R : Type) [CommRing R] : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] (E : Matrix I I R), E * E = E → FreeMat E

variable {E : Matrix I I R} {f : R} {r : ℕ}

lemma Framed.map {S : Type} [CommRing S] (φ : R →+* S)
    (h : Framed E f r) : Framed (E.map φ) (φ f) r := by
  obtain ⟨U,V,a,b⟩ := h
  refine ⟨U.map φ, V.map φ, ?_, ?_⟩
  · rw [← Matrix.map_mul, a]; ext; simp
  · rw [← Matrix.map_mul, b]
    ext i j; simp [Matrix.one_apply]; split <;> simp

lemma FreeMat.map {S : Type} [CommRing S] (φ : R →+* S)
    (h : FreeMat E) : FreeMat (E.map φ) := by
  obtain ⟨r,h⟩ := h
  exact ⟨r, by simpa using h.map φ⟩

lemma idempotent_map {S : Type} [CommRing S] (φ : R →+* S) (h : E * E = E) :
    E.map φ * E.map φ = E.map φ := by rw [← Matrix.map_mul, h]

lemma QuiltRing.equiv {S : Type} [CommRing S] (e : R ≃+* S) (h : QuiltRing S) :
    QuiltRing R := by
  intro I _ E p
  have := (h _ (idempotent_map e.toRingHom p)).map e.symm.toRingHom
  rwa [show ((E.map _).map _) = E by ext; simp] at this

section
variable (M : Submonoid R) {S : Type} [CommRing S] [Algebra R S] [IsLocalization M S]

private lemma clear_mat (U : Matrix I J S) :
    ∃ (s : M) (A : Matrix I J R),
      A.map (algebraMap R S) = algebraMap R S s • U := by
  obtain ⟨s,h⟩ := IsLocalization.exist_integer_multiples_of_finite M
    (Function.uncurry (fun i j => U i j))
  choose a ha using h
  refine ⟨s, Matrix.of (Function.curry a), ?_⟩
  ext i j
  exact (ha (i,j)).trans (Algebra.smul_def ..)

lemma spread (inj : Function.Injective (algebraMap R S))
    (h : FreeMat (E.map (algebraMap R S))) : ∃ (s : M) (r : ℕ), Framed E s r := by
  obtain ⟨r,U,V,a,b⟩ := h
  obtain ⟨s,A,ha⟩ := clear_mat M U
  obtain ⟨t,B,hb⟩ := clear_mat M V
  refine ⟨s*t,r,A,B,Matrix.map_injective inj ?_,Matrix.map_injective inj ?_⟩ <;> dsimp only
  · rw [Matrix.map_mul, ha, hb, Matrix.smul_mul, Matrix.mul_smul, a, one_smul, smul_smul]
    ext; simp
  · rw [Matrix.map_mul, hb, ha, Matrix.mul_smul, Matrix.smul_mul, b, one_smul, smul_smul]
    ext i j; by_cases e : i = j <;> simp [e]
end

omit [Fintype I] [Fintype J] in
lemma cancel [IsDomain R] {A B : Matrix I J R} (hf : f ≠ 0)
    (h : f • A = f • B) : A = B := by
  ext i j
  exact mul_left_cancel₀ hf (congrArg (fun M => M i j) h)

lemma on_range [IsDomain R] {U : Matrix I (Fin r) R} {V : Matrix (Fin r) I R}
    (hf : f ≠ 0) (a : U * V = f • E) (b : V * U = f • 1) :
    E * U = U ∧ V * E = V := by
  constructor
  · apply cancel hf
    rw [← Matrix.smul_mul, ← a, Matrix.mul_assoc, b, Matrix.mul_smul, Matrix.mul_one]
  · apply cancel hf
    rw [← Matrix.mul_smul, ← a, ← Matrix.mul_assoc, b, Matrix.smul_mul, Matrix.one_mul]

private lemma via {F : Matrix I I R} (q : F * F = F)
    {P Q : Matrix I I R} (u : P * Q = F) (v : Q * P = E)
    (h : FreeMat E) : FreeMat F := by
  obtain ⟨r,U,V,a,b⟩ := h
  rw [one_smul] at a b
  refine ⟨r, P * U, V * Q, ?_, ?_⟩
  · rw [one_smul, Matrix.mul_assoc, ← Matrix.mul_assoc U, a, ← v]
    simpa only [Matrix.mul_assoc] using (show (P * Q) * (P * Q) = F from by rw [u,q])
  · rw [one_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, v, ← a, Matrix.mul_assoc U, b,
      Matrix.mul_one, b]

lemma hop [IsDomain R] {F : Matrix I I R} (q : F * F = F)
    (nz : f ≠ 0) {U U' : Matrix I (Fin r) R} {V V' : Matrix (Fin r) I R}
    (a : U * V = f • E) (b : V * U = f • 1)
    (a' : U' * V' = f • F) (b' : V' * U' = f • 1)
    (d : ∃ D, U' = U + f • D)
    (h : FreeMat E) : FreeMat F := by
  obtain ⟨D,hd⟩ := d
  have p : f • (E + D * V) = U' * V := by
    rw [smul_add, ← a, hd, Matrix.add_mul, Matrix.smul_mul]
  have p' : f • (F - D * V') = U * V' := by
    rw [smul_sub, ← a', hd, Matrix.add_mul, Matrix.smul_mul, add_sub_cancel_right]
  refine via q (P := E + D * V) (Q := F - D * V') ?_ ?_ h
  · apply cancel nz; apply cancel nz
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, p, p', Matrix.mul_assoc, ← Matrix.mul_assoc V,
      b, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, a']
  · apply cancel nz; apply cancel nz
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, p, p', Matrix.mul_assoc, ← Matrix.mul_assoc V',
      b', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, a]

section Patch

open Polynomial

private def move (x : R[X]) : R[X] →+* R[X] := eval₂RingHom C x

variable {E : Matrix I I R[X]}

private lemma eval_frame {s : R} {U : Matrix I (Fin r) R[X]} {V : Matrix (Fin r) I R[X]}
    (a : U * V = C s • E) (b : V * U = C s • 1) (x : R[X]) :
    U.map (move x) * V.map (move x) = C s • E.map (move x) ∧
    V.map (move x) * U.map (move x) = C s • 1 := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, a, b]
  constructor
  · ext; simp [move]
  · ext i j; by_cases e : i = j <;> simp [e, move]

variable [IsDomain R]

private lemma shift (e : E * E = E) {s : R} (hs : s ≠ 0) (fr : Framed E (C s) r)
    (x y : R[X]) (d : C s ∣ y - x) :
    FreeMat (E.map (move x)) → FreeMat (E.map (move y)) := by
  obtain ⟨U,V,a,b⟩ := fr
  obtain ⟨a₁,b₁⟩ := eval_frame a b x
  obtain ⟨a₂,b₂⟩ := eval_frame a b y
  refine hop (idempotent_map _ e) (C_ne_zero.mpr hs) a₁ b₁ a₂ b₂ ?_
  have t i j : C s ∣ move y (U i j) - move x (U i j) := by
    rw [move, move]
    simpa only [eval_map, coe_eval₂RingHom] using d.trans (sub_dvd_eval_sub y x ((U i j).map C))
  choose z hz using t
  refine ⟨Matrix.of z, ?_⟩
  ext i j : 1
  exact (sub_eq_iff_eq_add'.mp (hz i j))

private def good (E : Matrix I I R[X]) : Ideal R where
  carrier := {s | ∀ x t, FreeMat (E.map (move x)) → FreeMat (E.map (move (x+C s*t)))}
  add_mem' {s s'} h g x t hx := by
    rw [map_add, add_mul, ← add_assoc]
    exact g _ _ (h _ _ hx)
  zero_mem' x t hx := by simpa
  smul_mem' a s h x t hx := by
    rw [smul_eq_mul, mul_comm a, map_mul, mul_assoc]
    exact h _ _ hx

/-- Patching criterion: around each maximal ideal downstairs there's
a frame with denominator in R. -/
lemma patch (base : QuiltRing R) (e : E * E = E)
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ s ∉ m, ∃ r, Framed E (C s) r) : FreeMat E := by
  have one : (1:R) ∈ good E := by
    rw [← Ideal.eq_top_iff_one]
    by_contra bad
    obtain ⟨m,hm,incl⟩ := Ideal.exists_le_maximal _ bad
    obtain ⟨s,hs,_,fr⟩ := h m hm
    refine hs (incl fun x t => shift e (fun hs0 : s = 0 => hs (hs0 ▸ m.zero_mem)) fr x (x+C s*t) ?_)
    rw [add_sub_cancel_left]
    exact dvd_mul_right ..

  have m0 : move (0 : R[X]) = C.comp (evalRingHom 0) := by ext <;> simp [move]
  have m1 : move (X : R[X]) = RingHom.id _ := by ext <;> simp [move]
  have z : FreeMat (E.map (move 0)) := by
    rw [m0]
    exact (base _ (idempotent_map (evalRingHom 0) e)).map C
  have := one 0 X z
  rw [zero_add, map_one, one_mul, m1] at this
  exact this

end Patch
end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt
