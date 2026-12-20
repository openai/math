module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Face

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

private lemma done_diag (goal : ∀ s : Face p, HasChart s.r) (r : LRes p p)
    (hw : ∀ g ∈ wild p, r.rho g 1 0 = 0)
    (ht : r.rho (tau p) 1 0 = 0) (hu : r.rho (tau p) 0 1 = 0)
    (hp : 2 < (p : ℕ)) : HasChart r := by
  have hf : r.rho (frob p) 1 0 = 0 :=
    (commute_diagonal ht hu (pair_ne hp r ht) (by
      rw [← map_mul, frob_mul_tau, map_mul, map_pow, diagonal_pow ht hu])).1
  have one : r.rho 1 1 0 = 0 := by rw [map_one]; rfl
  let S : Subgroup (G p) :=
    { carrier := {g | r.rho g 1 0 = 0}
      one_mem' := one
      mul_mem' := fun {g h} (hg : r.rho g 1 0 = 0) (hh : r.rho h 1 0 = 0) =>
        show r.rho (g*h) 1 0 = 0 by rw [map_mul,mm,hg,hh,zero_mul,mul_zero,add_zero]
      inv_mem' := fun {g} (hg : r.rho g 1 0 = 0) =>
        show r.rho g⁻¹ 1 0 = 0 by
          have ne := char_ne (ω p) g
          rw [← pair_eq r hg,mul_ne_zero_iff] at ne
          have hz : r.rho (g*g⁻¹) 1 0 = 0 := by rw [mul_inv_cancel]; exact one
          rw [map_mul,mm,hg,zero_mul,zero_add] at hz
          exact (mul_eq_zero.mp hz).resolve_left ne.2 }

  have hc : IsClosed (S : Set (G p)) :=
    isClosed_eq (r.continuous.matrix_elem 1 0) continuous_const
  have he := gloc_generates p S hc hw ht hf
  exact goal ⟨hp,r,fun g => show g ∈ S by rw [he]; trivial,hu⟩

lemma done_upper (hp : 2 < (p : ℕ)) (goal : ∀ s : Face p, HasChart s.r) (r : LRes p p)
    (hw : ∀ g ∈ wild p, r.rho g 1 0 = 0)
    (ht : r.rho (tau p) 1 0 = 0) : HasChart r := by
  let T := r.rho (tau p)
  let t := T 0 1 / (T 0 0 - T 1 1)
  let U : Mat (F p) := !![1,t;0,1]
  have hdet : U.det = 1 := by simp [U,Matrix.det_fin_two]
  obtain ⟨u,hu⟩ : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)
  let s : LRes p p := r.tilt u
  have slide (g) : s.rho g * U = U * r.rho g := by
    rw [← hu]
    exact turn_slide u _
  have same (g) : s.rho g 1 0 = r.rho g 1 0 := by
    simpa [mm,U] using entry_eq (slide g) 1 0
  apply HasChart.of_tilt r u
  refine done_diag goal s (fun g hg => (same g).trans (hw g hg))
    ((same _).trans ht) ?_ hp

  have first : s.rho (tau p) 0 0 = r.rho (tau p) 0 0 := by
    simpa [mm,U,ht] using entry_eq (slide (tau p)) 0 0
  have he : T 0 0 * t + s.rho (tau p) 0 1 = T 0 1 + t * T 1 1 := by
    simpa [mm,U,first] using entry_eq (slide (tau p)) 0 1
  have div : t * (T 0 0 - T 1 1) = T 0 1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (pair_ne hp r ht))
  rw [← div,mul_sub,sub_add_cancel,mul_comm] at he
  exact (add_eq_left).mp he

abbrev Vec (p : Nat.Primes) := Fin 2 → F p

open scoped Matrix

lemma align (r : LRes p p) {v : Vec p} (hv : v ≠ 0) :
    ∃ u : (Mat (F p))ˣ, ∀ g a, r.rho g *ᵥ v = (a : F p) • v →
      (r.tilt u).rho g 0 0 = a ∧ (r.tilt u).rho g 1 0 = 0 := by
  obtain ⟨b,c,h⟩ : ∃ b c, v 0 * c - b * v 1 ≠ 0 := by
    by_contra! hn
    apply hv
    funext i
    fin_cases i
    · simpa using hn 0 1
    · simpa using hn 1 0
  let M : Mat (F p) := !![v 0,b;v 1,c]
  have det : M.det ≠ 0 := by rw [Matrix.det_fin_two]; exact h
  obtain ⟨m,e⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
  let u := m⁻¹
  have col : m.val *ᵥ Pi.single 0 1 = v := by
    rw [Matrix.mulVec_single_one,e]
    funext i
    fin_cases i <;> rfl
  have he : u.val *ᵥ v = Pi.single 0 1 :=
    calc
      _ = u.val *ᵥ m.val *ᵥ Pi.single 0 1 := by rw [col]
      _ = _ := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

  refine ⟨u,fun g a hg => ?_⟩
  have e' : (r.tilt u).rho g *ᵥ Pi.single 0 1 = a • Pi.single 0 1 := by
    rw [← he, Matrix.mulVec_mulVec, Resid.tilt_rho, turn_slide, ← Matrix.mulVec_mulVec,
        hg, Matrix.mulVec_smul]
  rw [Matrix.mulVec_single_one] at e'
  exact ⟨by simpa using congrFun e' 0, by simpa using congrFun e' 1⟩

end OAI.NumberTheory.RankCircuits.XL.Pit
