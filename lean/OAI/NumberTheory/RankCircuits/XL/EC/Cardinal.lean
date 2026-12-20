module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Frames

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North Gal Gal.Frames
open Nat (Primes)

variable {p : Primes} {r : GRes p}

def Framed (r : GRes p) : Prop := r.rho conjInf = sign (ZMod p)

theorem framedTilt (hp : 3 ≤ p.val) (r : GRes p) :
    ∃ u, Framed (r.tilt u) :=
  invol_sign (two_ne hp)
    (by rw [← map_pow, conjInf_sq, map_one])
    (by rw [r.det_rho, cycl₁_conjInf]; rfl)

def tone {R : Type*} [CommRing R] (i : Fin 2) : R := if i=0 then 1 else -1

theorem cross {R : Type*} [CommRing R] (i j : Fin 2) :
    1 + tone i * tone j = if i = j then (2:R) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [tone,one_add_one_eq_two]

theorem Framed.eqn (hr : Framed r) : r.rho conjInf = Matrix.diagonal tone := by
  rw [hr]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem isolate (hr : Framed r) (i j : Fin 2) (g : GQ) :
    Matrix.single i j (2*2*r.rho g i j) ∈ Submodule.span (ZMod p) (Set.range r.rho) := by
  let a : ZMod p := tone i
  let b : ZMod p := tone j
  let S := Submodule.span (ZMod p) (Set.range r.rho)
  have m (h) : r.rho h ∈ S := Submodule.subset_span ⟨_,rfl⟩
  have mem := S.add_mem (S.add_mem (m g) (S.smul_mem a (m (conjInf*g))))
    (S.add_mem (S.smul_mem b (m (g*conjInf))) (S.smul_mem (a*b) (m (conjInf*g*conjInf))))
  refine (congrArg (· ∈ S) ?_).mpr mem
  rw [map_mul,map_mul,map_mul,map_mul,hr.eqn]
  apply Matrix.ext
  intro k l
  simp only [Matrix.single_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, smul_eq_mul, a, b]
  trans (1+tone i*tone k)*(1+tone j*tone l)*r.rho g k l
  · rw [cross,cross]
    split_ifs with e <;> simp_all
  ring

theorem Framed.irred (hr : Framed r) (hp : 3 ≤ p.val)
    (b : ∃ g, r.rho g 0 1 ≠ 0) (c : ∃ g, r.rho g 1 0 ≠ 0) : r.Irred := by
  have filled (i j) : ∃ g, r.rho g i j ≠ 0 := by
    fin_cases i <;> fin_cases j
    · exact ⟨1,by simp⟩
    · exact b
    · exact c
    · exact ⟨1,by simp⟩
  refine top_unique ?_
  intro M hM
  clear hM
  induction M using Matrix.induction_on with
  | h_add M N h k => exact Submodule.add_mem _ h k
  | h_std_basis i j x =>
    obtain ⟨g,hg⟩ := filled i j
    have ne := mul_ne_zero (mul_ne_zero (two_ne hp) (two_ne hp)) hg
    have s := Submodule.smul_mem _ (x / (2*2*r.rho g i j)) (isolate hr i j g)
    rwa [Matrix.smul_single, smul_eq_mul, div_mul_cancel₀ _ ne] at s

theorem dark {K : Type*} [Field K] (M : Mat K)
    (h : ¬ IsSquare (M.trace ^ 2 - 4 * M.det)) : M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 := by
  apply mul_ne_zero_iff.mp
  intro e
  apply h
  rw [Matrix.trace_fin_two,Matrix.det_fin_two,e]
  exact ⟨M 0 0 - M 1 1, by ring⟩

/-- Nonsplit discriminant test, using also oddness. -/
theorem irred_of_dark (hp : 3 ≤ p.val) (g : GQ)
    (h : ¬ IsSquare ((r.tr g) ^ 2 - 4 * (cycl₁ p g : ZMod p))) : r.Irred := by
  obtain ⟨u,hu⟩ := framedTilt hp r
  rw [← r.tilt_tr u g, ← (show GRes p from r.tilt u).det_rho] at h
  have both := dark ((r.tilt u).rho g) h
  exact (r.tilt_irred u).mp (hu.irred hp ⟨g,both.1⟩ ⟨g,both.2⟩)
