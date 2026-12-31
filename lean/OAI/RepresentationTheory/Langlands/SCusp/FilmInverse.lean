module

public import OAI.RepresentationTheory.Langlands.SCusp.Film

/-!
# Inverting weighted matrices
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type}

variable [Fintype n]
variable {w z v : n → ℝ} {t s : ℝ} {A B : M n K} {a b : M n (resField K)}

lemma worse (h : ¬ Clears w z t A) :
    ∃ s < t, ∃ a ≠ 0, Film w z s A a := by
  classical
  let P := {p : n × n // A p.1 p.2 ≠ 0}
  have : Nonempty P := by
    by_contra hc
    have : A = 0 := Matrix.ext fun i j => by_contra fun hn => hc ⟨⟨(i,j),hn⟩⟩
    exact h (this ▸ Film.zero.clears)
  choose r hr using fun p : P => exists_radius p.property
  let f (p : P) := r p + w p.val.1 - z p.val.2
  obtain ⟨p,-,hp⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨a,ha⟩ : Clears w z (f p) A := by
    rw [clears_iff]
    intro i j
    by_cases hn : A i j = 0
    · rw [hn,norm_zero]
      exact (radius_pos ..).le
    let q : P := ⟨(i,j),hn⟩
    rw [show ‖A i j‖ = radius K (r q) from hr q, (radius_anti K).le_iff_ge]
    have hh : f p ≤ r q + w i - z j := hp q (Finset.mem_univ _)
    unfold cost; linarith
  have lt : f p < t := by
    by_contra! hn
    rcases lt_or_eq_of_le hn with hn|rfl
    · exact h (ha.drop hn).clears
    · exact h ha.clears
  refine ⟨_,lt,a,?_,ha⟩
  rintro rfl
  have := stricter_iff.mp ha p.val.1 p.val.2
  rw [hr, (radius_anti K).lt_iff_gt] at this
  unfold cost f at this
  linarith

variable [DecidableEq n]

lemma Film.inv {g : (M n K)ˣ} {u : (M n (resField K))ˣ}
    (h : Film w z t g.val u.val) : Film z w (-t) (g⁻¹).val (u⁻¹).val := by
  by_cases hc : Clears z w (-t) (g⁻¹).val
  · obtain ⟨b,hb⟩ := hc
    have k := h.mul hb
    rw [add_neg_cancel,Units.mul_inv] at k
    rwa [show (u⁻¹).val = b from u.isUnit.mul_right_inj.mp (by rw [k.unique .one,Units.mul_inv])]
  · obtain ⟨s,hs,b,hne,hb⟩ := worse hc
    have k := h.mul hb
    rw [Units.mul_inv] at k
    exact (hne (u.isUnit.mul_right_inj.mp (by rw [mul_zero]; exact k.unique (Film.one.drop (by linarith))))).elim

lemma Film.unit (h : Film w w t A a) (ha : IsUnit a) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det] at ha ⊢
  exact (h.det.ne ha.ne_zero).isUnit

end OAI.RepresentationTheory.Langlands.SCusp
