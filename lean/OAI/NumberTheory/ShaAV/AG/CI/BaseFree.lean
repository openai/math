module

public import OAI.NumberTheory.ShaAV.PV.Forms
import OAI.NumberTheory.ShaAV.AG.CI.Macaulay
import OAI.NumberTheory.ShaAV.AV.Equations
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Base point free systems

Uniform linear bound for generation of high degree forms, by the
homogeneous bound with fixed equations adjoined.
-/

public section

namespace SAV

open MvPolynomial

namespace CI

variable (X : PV)

/-- Fixed homogeneous generators. -/
structure Generators where
  ι : Type
  poly : ι → MvPolynomial X.ι ℂ
  degree : ι → ℕ
  homogeneous (i) : (poly i).IsHomogeneous (degree i)
  span : Ideal.span (Set.range poly) = X.I
  bound : ℕ
  le_bound (i) : degree i ≤ bound

namespace Generators

variable {X} (G : Generators X)

lemma ev (i) : X.ev (G.poly i) = 0 := by
  have h : G.poly i ∈ X.I := by
    rw [← G.span]
    exact Ideal.subset_span ⟨_, rfl⟩
  exact PV.ev_eq_zero_of_mem_I h

lemma cut {u : X.ι → ℂ} (hu : u ≠ 0) (hv : ∀ i, eval u (G.poly i) = 0) :
    ∃ (x : X) (c : ℂ), u = c • X.coord x := by
  have hk : X.I ≤ RingHom.ker (eval u) := by
    rw [← G.span, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact hv i
  refine X.cut_smul hu fun d p hp hv => hk ?_
  exact (PV.mem_I_homogeneous hp).mpr (funext fun x => (X.ev_apply p x).trans (hv x))

lemma join_homogeneous {κ : Type*} {P : κ → MvPolynomial X.ι ℂ} {d : κ → ℕ}
    (hP : ∀ i, (P i).IsHomogeneous (d i)) :
    ∀ i, (Sum.elim G.poly P i).IsHomogeneous (Sum.elim G.degree d i) := by
  rintro (i | i)
  · exact G.homogeneous i
  · exact hP i

lemma ev_mul_span {κ : Type*} {P : κ → MvPolynomial X.ι ℂ} {d : κ → ℕ}
    {f : κ → X → ℂ} (hP : ∀ i, (P i).IsHomogeneous (d i))
    (he : ∀ i, X.ev (P i) = f i)
    {m : ℕ} {p : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous m)
    (h : p ∈ Ideal.span (Set.range (Sum.elim G.poly P))) :
    X.ev p ∈ Submodule.span ℂ {g | ∃ i, ∃ q ∈ X.forms (m - d i), g = q * f i} := by
  refine hom_induction (G.join_homogeneous hP) hp h ?_ ?_ ?_
  · rw [map_zero]
    exact zero_mem _
  · intro _ _ a b
    rw [map_add]
    exact add_mem a b
  · rintro (i | i) n q hn hq <;> rw [map_mul]
    · rw [Sum.elim_inl, G.ev, mul_zero]
      exact zero_mem _
    · rw [Sum.elim_inr, he]
      refine Submodule.subset_span ⟨i, _, ?_, rfl⟩
      rw [Sum.elim_inr] at hn
      rw [← hn, Nat.add_sub_cancel]
      exact X.ev_mem hq

lemma baseFree {κ : Type*} {d : κ → ℕ} {D m : ℕ} {f : κ → X → ℂ}
    (hG : G.bound ≤ D) (hd : ∀ i, d i ≤ D) (hm : Fintype.card X.ι * D < m)
    (hf : ∀ i, f i ∈ X.forms (d i)) (hz : ∀ x, ∃ i, f i x ≠ 0) :
    X.forms m ≤ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - d i), p = q * f i} := by
  choose P hP hPe using fun i => X.mem_forms.mp (hf i)
  let Q := Sum.elim G.poly P
  let e := Sum.elim G.degree d
  have he : ∀ i, e i ≤ D := by
    rintro (i | i)
    · exact (G.le_bound i).trans hG
    · exact hd i
  have hzero : ∀ u, (∀ i, eval u (Q i) = 0) → u = 0 := by
    intro u h
    by_contra hu
    obtain ⟨x,c,rfl⟩ := G.cut hu fun i => h (.inl i)
    have hc : c ≠ 0 := by rintro rfl; exact hu (zero_smul ..)
    obtain ⟨i,hi⟩ := hz x
    have hi' : eval (c • X.coord x) (P i) = 0 := h (.inr i)
    rw [(hP i).eval_smul, ← X.ev_apply, hPe] at hi'
    exact mul_ne_zero (pow_ne_zero _ hc) hi hi'
  intro g hg
  obtain ⟨p, hp, rfl⟩ := X.mem_forms.mp hg
  refine G.ev_mul_span hP hPe hp (macaulay_mem (G.join_homogeneous hP) he hzero ?_ hp)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hm

end Generators

instance : Nonempty (Generators X) := by
  choose d hd using fun p : X.equations => PV.equations_homogeneous p.property
  refine ⟨⟨X.equations, Subtype.val, d, hd, ?_, Finset.univ.sup d, ?_⟩⟩
  · simpa using X.span_equations
  · exact fun i => Finset.le_sup (f := d) (Finset.mem_univ i)

end CI

namespace PV

variable (X : PV)

lemma exists_baseFree_mixed :
    ∃ c : ℕ, 0 < c ∧ ∀ {ι : Type} {d : ι → ℕ} {D m : ℕ} {f : ι → X → ℂ},
      0 < D → (∀ i, d i ≤ D) → c * D ≤ m → (∀ i, f i ∈ X.forms (d i)) →
      (∀ x, ∃ i, f i x ≠ 0) →
      X.forms m ≤ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - d i), p = q * f i} := by
  obtain ⟨G⟩ : Nonempty (CI.Generators X) := inferInstance
  refine ⟨Fintype.card X.ι * (G.bound + 1) + 1, Nat.succ_pos _, ?_⟩
  intro ι d D m f hD hd hm hf hz
  refine G.baseFree (D := (G.bound + 1) * D) ?_ (fun i => ?_) ?_ hf hz
  · exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hD)
  · exact (hd i).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · rw [← mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hD) hm

/-- Base point free systems of forms of degree `d` generate in all degrees above a
fixed linear bound in `d`. -/
lemma exists_baseFree :
    ∃ c : ℕ, 0 < c ∧ ∀ {ι : Type} {d m : ℕ} {f : ι → X → ℂ},
      0 < d → c * d ≤ m → (∀ i, f i ∈ X.forms d) → (∀ x, ∃ i, f i x ≠ 0) →
      X.forms m ≤ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - d), p = q * f i} := by
  obtain ⟨c, hc, h⟩ := X.exists_baseFree_mixed
  exact ⟨c, hc, fun hd => h hd (fun _ => le_rfl)⟩

end PV
end SAV
