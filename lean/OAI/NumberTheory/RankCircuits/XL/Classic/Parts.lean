module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Duet
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Weight decomposition of piecewise-polynomial rendered series, keeping track under scaling. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Analytic Quasi MvPolynomial

namespace Duet

def split (N d : ℕ) : AddSubmonoid (ℕ → X → ℂ) where
  carrier := {f | ∃ Q : ℕ → PowerSeries ℂ, (∀ w, Q w ∈ qm (N^2) w) ∧
    ∀ u : ℕ, (u : ℂ)^2 • render (f u) =
      ∑ w ∈ Finset.range (d+1), (u : ℂ)^w • Q w}
  zero_mem' := ⟨fun _ => 0, fun _ => Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro f g ⟨Q,hq,hf⟩ ⟨S,hs,hg⟩
    refine ⟨fun w => Q w + S w, fun w => Submodule.add_mem _ (hq w) (hs w), ?_⟩
    simp [smul_add, Finset.sum_add_distrib, hf, hg]

variable {N d : ℕ} [NeZero N] [Lantern]

theorem split_cell {r : R N} (h : ∀ i, r i ≠ 0) {e : Index}
    (he : Finsupp.degree e + 2 ≤ d) (c : ℂ) :
    (fun u : ℕ => (u : ℂ) ^ Finsupp.degree e • c • cell r e) ∈ split N d := by
  refine ⟨fun w => if w = Finsupp.degree e + 2 then c • render (cell r e) else 0, ?_, ?_⟩
  · intro w
    dsimp only
    split
    · subst w; exact Submodule.smul_mem _ _ (cell_qm h e)
    · exact Submodule.zero_mem _
  · intro u
    simp [he, ← mul_smul]
    congr 1
    ring

variable {K : Type*} [CommRing K]

def scaled (σ : K →+* ℂ) (P : MvPolynomial (Fin 4) K) (u : ℕ) (x : X) : ℂ :=
  σ (P.eval (fun i => (u : K) * x i))

omit [Lantern] in
theorem scaled_sum (σ : K →+* ℂ) (P : MvPolynomial (Fin 4) K) (u : ℕ) (x : X) :
    scaled σ P u x =
      ∑ e ∈ P.support, (u : ℂ)^Finsupp.degree e * (σ (P.coeff e) * ∏ i, (x i : ℂ)^e i) := by
  rw [scaled, MvPolynomial.eval_eq, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.prod_subset (Finset.subset_univ _)]
  · simp only [map_mul, map_prod, map_pow, map_natCast, map_intCast,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    ring
  · intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

theorem split_piece (σ : K →+* ℂ) (c : ℂ)
    {r : R N} (h : ∀ i, r i ≠ 0)
    (P : MvPolynomial (Fin 4) K) (hd : P.totalDegree + 2 ≤ d) :
    (fun u x => if res N x = r then c * scaled σ P u x else 0) ∈ split N d := by
  let term (e : Index) (u : ℕ) :=
    (u : ℂ) ^ Finsupp.degree e • (c * σ (P.coeff e)) • cell r e
  have ht (e) (he : e ∈ P.support) : term e ∈ split N d :=
    split_cell h ((Nat.add_le_add_right (le_totalDegree he) _).trans hd) _
  convert (split N d).sum_mem ht using 1
  funext u x
  by_cases hx : res N x = r
  · simp only [hx, ite_true, Finset.sum_apply, term, Pi.smul_apply, smul_eq_mul, cell,
      scaled_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp [hx, term, cell]

def orchestra (σ : K →+* ℂ) (c : ℂ) (P : R N → MvPolynomial (Fin 4) K)
    (u : ℕ) (x : X) : ℂ :=
  if ∀ i, res N x i ≠ 0 then c * scaled σ (P (res N x)) u x else 0

theorem orchestra_split (σ : K →+* ℂ) (c : ℂ) (P : R N → MvPolynomial (Fin 4) K)
    (hd : ∀ r, (P r).totalDegree + 2 ≤ d) :
    ∃ Q : ℕ → PowerSeries ℂ, (∀ w, Q w ∈ qm (N^2) w) ∧
      ∀ u : ℕ, (u : ℂ)^2 • render (orchestra σ c P u) =
        ∑ w ∈ Finset.range (d+1), (u : ℂ)^w • Q w := by
  change orchestra σ c P ∈ split N d
  let piece (r : R N) (u : ℕ) (x : X) :=
    if res N x = r then c * scaled σ (P r) u x else 0
  let s := Finset.univ.filter (fun r : R N => ∀ i, r i ≠ 0)
  have hp (r) (h : r ∈ s) : piece r ∈ split N d :=
    split_piece σ c (Finset.mem_filter.mp h).2 _ (hd r)
  convert (split N d).sum_mem hp using 1
  funext u x
  simp [piece, s, orchestra]

end Duet
end OAI.NumberTheory.RankCircuits.XL.Classic
