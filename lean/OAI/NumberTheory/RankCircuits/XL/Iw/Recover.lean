module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Pale
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
local notation "O" => ℤ_[p]
local notation "G" => (ball p 2)
variable {n m d e : ℕ}

open Color

local notation "q" => ((p.val : O)^2)

lemma pale_corr (v : G → Fin 4 → O) (hv : ∀ i, Pale m 1 (fun u => v u i))
    (i : Fin 4) : Pale m 4 (fun u => corr O q (v u) i) := by
  have yz := (hv 1).mul (hv 2)
  have c := (((hv 1).sub (hv 2)).mono (show 1 ≤ 2 by decide)).add (yz.scale q)
  have d := ((hv 2).neg.mono (show 1 ≤ 2 by decide)).add (yz.scale q)
  have a := ((hv 2).mono (show 1 ≤ 3 by decide)).add (((hv 0).mul c).scale q)
  have b := (((hv 0).add (hv 2)).mono (show 1 ≤ 3 by decide)).add (((hv 0).mul d).scale q)
  fin_cases i
  · exact (((hv 0).mul c).mono (by decide)).add ((hv 3).mul a)
  · exact (((hv 0).mul d).mono (by decide)).add ((hv 3).mul b)
  · exact (yz.mono (by decide)).add (((hv 3).mul c).mono (by decide))
  · exact (yz.mono (by decide)).add (((hv 3).mul d).mono (by decide))

lemma pale_inverse (hp : 3 ≤ p.val) (v : G → Fin 4 → O)
    (hv : ∀ i, Pale m 1 (fun u => tint O q (v u) i)) :
    ∀ i, Pale m 1 (fun u => v u i) := by
  obtain ⟨h, he⟩ := half_exists p hp
  induction m with
  | zero => exact fun _ => pale_coarse
  | succ m ih =>
    have c := pale_corr v (ih fun i => (hv i).previous)
    have l (i) : Pale (m+1) 1 (fun u => lin O (v u) i) := by
      have := (hv i).sub (((c i).scale p.val).slide (d := 1))
      simpa only [tint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_two, mul_assoc,
        add_sub_cancel_right] using this
    have a (i) : Pale (m+1) 1 (fun u => unlin O h (lin O (v u)) i) := by
      have t := ((l 0).sub (l 3)).scale h
      fin_cases i
      · exact (l 1).sub t
      · exact (l 2).add t
      · exact t
      · exact (l 3).add t
    simpa only [unlin_lin O h he] using a

open MvPolynomial

lemma day_scaled (i : Fin 4) (f : G → O)
    (hf : ∀ u, entries u.val i - entries 1 i = q * f u) :
    Day 1 f := by
  have qne : ((q : O) : ℚ_[p]) ≠ 0 := by simp [p.property.ne_zero]
  refine ⟨C (((q : O) : ℚ_[p])⁻¹) * (X i - C ((entries 1 i : O) : ℚ_[p])), ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  · intro u
    rw [map_mul, map_sub, eval_X, eval_C, eval_C, colors, ← PadicInt.coe_sub, hf,
      PadicInt.coe_mul, inv_mul_cancel_left₀ qne]

lemma pale_coords (hp : 3 ≤ p.val) (v : G → Fin 4 → O)
    (hv : ∀ u, (prism p (v u))⁻¹ * u.val ∈ ball p (m+2)) :
    ∀ i, Pale m 1 (fun u => v u i) := by
  apply pale_inverse hp
  intro i
  have (u : G) : _ := (iball_iff_dvd p 2 u.val).mp u.property
  choose c hc using this
  have tin : Pale m 1 (fun u => tint O q (v u) i - c u i) := by
    apply pale_tiny
    intro u
    rw [← residue_eq_iff]
    have e : entries u.val = entries 1 + q • c u := by
      funext j
      exact (sub_eq_iff_eq_add.mp (hc u j)).trans (add_comm ..)
    exact congrFun ((prism_iff_ball p m _ e).mp (hv u)) i
  simpa using tin.add ((day_scaled i _ (fun u => hc u i)).pale m)

end OAI.NumberTheory.RankCircuits.XL.Iw
