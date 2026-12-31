module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Forms
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# From binary forms to one variable

Used for Siegel's lemma and factorization in §18.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open AddMonoidAlgebra
open Polynomial hiding map

variable {R S : Type} [CommRing R] [CommRing S]

def affine : R[PairN] →ₐ[R] Polynomial R := evalB 1 X

def pack (n : ℕ) (f : Polynomial R) : R[PairN] :=
  writeW (win (n + 1)) (fun i => f.coeff i.val)

lemma affine_single (a : PairN) (r : R) : affine (single a r) = r • X ^ a.2 := by
  rw [affine, evalB_single, one_pow, one_mul]

lemma affine_cst (r : R) : affine (cst r) = C r := by
  simp [cst_apply, affine_single, smul_eq_C_mul]

lemma affine_write (n : ℕ) (x : Fin n → R) (j : ℕ) :
    (affine (writeW (win n) x)).coeff j = if h : j < n then x ⟨j, h⟩ else 0 := by
  simp only [writeW, map_sum, map_smul, affine_single, win_apply, one_smul]
  simp only [finsetSum_coeff, Polynomial.coeff_smul, coeff_X_pow, smul_eq_mul]
  split
  · rename_i h
    rw [Finset.sum_eq_single_of_mem (⟨j, h⟩ : Fin n) (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      rw [ite_eq_right (fun he => hi (Fin.ext he.symm)), mul_zero]
  · exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega), mul_zero]


variable {n : ℕ}

lemma Homog.on_win {F : R[PairN]} (h : Homog wt n F) :
    On (· ∈ Set.range (win (n + 1))) F :=
  fun _ ha => range_win.mpr (by rw [h ha])

lemma Homog.write (x : Fin (n + 1) → R) : Homog wt n (writeW (win _) x) :=
  On.mono (writeW_on ..) (fun _ h => Nat.succ.inj (range_win.mp h))

lemma pack_homog (n : ℕ) (f : Polynomial R) : Homog wt n (pack n f) := .write _

lemma Homog.pack_affine {F : R[PairN]} (h : Homog wt n F) : pack n (affine F) = F := by
  rw [← writeW_readW h.on_win]
  unfold pack
  congr 1
  funext i
  rw [affine_write, dite_eq_left i.isLt]

lemma affine_pack {f : Polynomial R} (hf : f.natDegree ≤ n) :
    affine (pack n f) = f := by
  ext j
  rw [pack, affine_write]
  split
  · rfl
  · symm
    exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma affine_inj {F G : R[PairN]} (h : Homog wt n F) (g : Homog wt n G)
    (e : affine F = affine G) : F = G := by
  rw [← h.pack_affine, e, g.pack_affine]


lemma Homog.deg_affine {F : R[PairN]} (h : Homog wt n F) : (affine F).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [← writeW_readW h.on_win, affine_write, dite_eq_right (by omega)]

def coords : Option R → R × R
  | none => (0, -1)
  | some x => (1, x)

lemma coords_map (σ : R →+* S) (p : Option R) :
    pairMap σ (coords p) = coords (p.map σ) := by
  apply Prod.ext
  · change σ (coords p).1 = _
    cases p <;> simp [coords]
  · change σ (coords p).2 = _
    cases p <;> simp [coords]

variable {K : Type} [Field K] [IsAlgClosed K]

private lemma root_step (f : Polynomial K) (hf : f.natDegree ≤ n + 1) :
    ∃ (p : Option K) (g : Polynomial K), g.natDegree ≤ n ∧
      f = affine (lin (coords p)) * g := by
  by_cases h : f.natDegree ≤ n
  · exact ⟨none, f, h, by simp [coords, lin_eq, affine_single]⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f
    (fun e => h (by simp [natDegree, e]))
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr hx
  refine ⟨some x, g, ?_, ?_⟩
  · by_cases hg : g = 0
    · simp [hg]
    rw [natDegree_mul (X_sub_C_ne_zero _) hg, natDegree_X_sub_C] at hf
    omega
  · simp [coords, lin_eq, affine_single, smul_eq_C_mul]


def assemble (l : List (Option R)) (c : R) : R[PairN] :=
  (l.map fun p => lin (coords p)).prod * cst c

lemma assemble_nil (c : R) : assemble [] c = cst c := by simp [assemble]

lemma assemble_cons (p : Option R) (l : List (Option R)) (c : R) :
    assemble (p :: l) c = lin (coords p) * assemble l c := by
  simp [assemble, mul_assoc]

lemma assemble_map (σ : R →+* S) (l : List (Option R)) (c : R) :
    mapRingHom _ σ (assemble l c) = assemble (l.map (Option.map σ)) (σ c) := by
  induction l with
  | nil => simp [assemble_nil, cst_apply]
  | cons p l ih => simp [assemble_cons, lin_map, coords_map, ih]

lemma assemble_homog (l : List (Option R)) (c : R) : Homog wt l.length (assemble l c) := by
  induction l with
  | nil => rw [assemble_nil]; exact .cst _
  | cons p l ih =>
    rw [assemble_cons, List.length_cons, Nat.add_comm]
    exact (Homog.lin _).mul ih


lemma Homog.factor {F : K[PairN]} (h : Homog wt n F) :
    ∃ (l : List (Option K)) (c : K), l.length = n ∧ F = assemble l c := by
  induction n generalizing F with
  | zero =>
    refine ⟨[], (affine F).coeff 0, rfl, affine_inj h (assemble_homog ..) ?_⟩
    rw [assemble_nil, affine_cst]
    exact eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h.deg_affine)
  | succ n ih =>
    obtain ⟨p, g, hg, he⟩ := root_step _ h.deg_affine
    obtain ⟨l, c, rfl, e⟩ := ih (pack_homog n g)
    refine ⟨p :: l, c, rfl, affine_inj h (assemble_homog ..) ?_⟩
    rw [he, assemble_cons, ← e, map_mul, affine_pack hg]

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
