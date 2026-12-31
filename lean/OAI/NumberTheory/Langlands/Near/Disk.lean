module

public import OAI.NumberTheory.Langlands.Near.Reading
import OAI.AlgebraicGeometry.Langlands.TateAlg.Weierstrass

/-!
# Disk division and removal of all zeros
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open NearDisc

/-- Weak Nullstellensatz and Noetherian property for the closed disk. -/
class DiskLaw : Prop where
  noeth (p : ℕ) [Fact p.Prime] : IsNoetherianRing (Series p)
  unit {p : ℕ} [Fact p.Prime] (f : Series p) :
    (∀ x, eval x f ≠ 0) → IsUnit f

variable {p : ℕ} [Fact p.Prime]

lemma analytic_mul (a) (ha : a ∈ analytic p) (b) (hb : b ∈ analytic p) :
    ‖a*b‖ = ‖a‖ * ‖b‖ := by
  obtain ⟨_, rfl⟩ := exists_reading ha
  obtain ⟨_, rfl⟩ := exists_reading hb
  rw [← map_mul, norm_reading, norm_mul, norm_reading, norm_reading]

/-- T - x. -/
def pin (x : D p) := coord p - algebraMap (Cp p) _ x

lemma pin_mem (x : D p) : pin x ∈ analytic p :=
  sub_mem (coord_mem p) ((analytic p).algebraMap_mem _)

@[simp] lemma pin_self (x : D p) : pin x x = 0 := sub_self (x : Cp p)

open AlgebraicGeometry.Langlands.TateAlg

private lemma represents (x : D p) : ∃ f : Series p, Distinguished 1 f ∧ reading f = pin x := by
  refine ⟨ofPolynomial (Polynomial.X - Polynomial.C (x : Cp p)), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [norm_le_iff_one]; intro i
    rw [coeffOne_ofPolynomial, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs
    · omega
    · simp
    · simp only [zero_sub, norm_neg]; exact x.property
    · simp
  · rw [coeffOne_ofPolynomial]; simp
  · intro i hi
    rw [coeffOne_ofPolynomial, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
      ite_eq_right hi.ne, ite_eq_right (by omega), sub_zero, norm_zero]
    exact zero_lt_one
  · simp [pin]

@[simp] lemma norm_pin (x : D p) : ‖pin x‖ = 1 := by
  obtain ⟨f, d, e⟩ := represents x
  rw [← e, norm_reading, d.norm_eq]

lemma pin_div (x : D p) (a) (ha : a ∈ analytic p) (hx : a x = 0) :
    ∃ b ∈ analytic p, pin x * b = a := by
  obtain ⟨g, rfl⟩ := exists_reading ha
  obtain ⟨f, d, e⟩ := represents x
  obtain ⟨q, r, rfl, hr⟩ := d.exists_division g
  refine ⟨reading q, reading_mem _, ?_⟩
  have deg : r.degree ≤ 0 := by
    generalize r.degree = n at hr ⊢
    cases n with
    | bot => exact bot_le
    | coe n =>
      exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hr))
  rw [Polynomial.eq_C_of_degree_le_zero deg, ofPolynomial_C, map_add, map_mul, e,
    reading.commutes] at hx ⊢
  simp at hx
  simp [hx, mul_comm]

/-- Once the last coefficient has degree zero. -/
private lemma constant {f : Series p} (hf : IsUnit f) :
    ∃ c, ‖c‖ = ‖f‖ ∧ ‖f - algebraMap (Cp p) _ c‖ < ‖f‖ := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hf
  obtain ⟨i, hi⟩ := exists_last oneOrder hf.ne_zero
  obtain ⟨j, hj⟩ := exists_last oneOrder (right_ne_zero_of_mul (hg.symm ▸ one_ne_zero))
  have h := (hi.mul hj (by rw [norm_mul, hi.eq, hj.eq])).2
  rw [hg] at h
  have ij : i + j = 0 := by
    by_contra ne
    have e := h.eq
    rw [norm_one, ← map_one (algebraMap (Cp p) (Series p)), coeff_algebraMap, ite_eq_right ne,
      norm_zero] at e
    exact zero_ne_one e
  have := (add_eq_zero_iff_of_nonneg zero_le zero_le).mp ij
  rw [this.1] at hi
  refine ⟨_, hi.eq, norm_lt_iff.mpr (fun k => ?_)⟩
  rw [map_sub, coeff_algebraMap]
  split
  · next e =>
      subst k
      simpa using hi.pos
  · next ne =>
      rw [sub_zero]
      apply hi.lt
      change (0 : ℕ) < k ()
      by_contra! hz
      apply ne
      ext
      exact Nat.eq_zero_of_le_zero hz

structure Perfect (a : Row (D p) (Cp p)) : Prop where
  inv : ∃ b ∈ analytic p, a*b = 1
  close : ∃ c, ‖c‖ = ‖a‖ ∧ ‖a - algebraMap (Cp p) _ c‖ < ‖a‖

private lemma perfect {f : Series p} (h : IsUnit f) : Perfect (reading f) := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp h
  refine ⟨⟨_, reading_mem g, by rw [← map_mul, hg, map_one]⟩, ?_⟩
  obtain ⟨c, hc, he⟩ := constant h
  refine ⟨c, ?_⟩
  rw [← reading.commutes, ← map_sub, norm_reading, norm_reading]
  exact ⟨hc, he⟩

variable [DiskLaw]

lemma remove_zeros {α : Type*} (P : α → Prop) (a : α → Row (D p) (Cp p))
    (mem : ∀ i, P i → a i ∈ analytic p)
    (k : ℕ) (pos : 0 < k)
    (step : ∀ i, P i → ∀ x, a i x = 0 → ∃ j, P j ∧ pin x ^ k * a j = a i)
    (o : α) (ho : P o) (hn : 0 < ‖a o‖) :
    ∃ j, P j ∧ ‖a j‖ = ‖a o‖ ∧ Perfect (a j) := by
  let pool : Set (Series p) := {f | ‖f‖ = ‖a o‖ ∧ ∃ i, P i ∧ reading f = a i}
  have ne : pool.Nonempty := by
    obtain ⟨f, e⟩ := exists_reading (mem o ho)
    exact ⟨f, by rw [← e, norm_reading], o, ho, e⟩
  have := DiskLaw.noeth p
  have wf : WellFounded (α := Series p) DvdNotUnit := wellFounded_dvdNotUnit
  obtain ⟨f, ⟨n, i, hi, e⟩, mini⟩ := wf.has_min pool ne
  refine ⟨i, hi, ?_⟩
  rw [← e, norm_reading]
  refine ⟨n, perfect (DiskLaw.unit _ (fun x he => ?_))⟩
  obtain ⟨j, hj, hjf⟩ := step i hi x (by rw [← e]; exact he)
  obtain ⟨g, hg⟩ := exists_reading (mem _ hj)
  obtain ⟨t, td, te⟩ := represents x
  have eq : f = g * t ^ k := by
    apply reading_isometry.injective
    rw [mul_comm, map_mul, map_pow, hg, te, e, hjf]
  have ng : ‖g‖ = ‖a o‖ := by
    rwa [eq, norm_mul, norm_pow, td.norm_eq, one_pow, mul_one] at n
  apply mini g ⟨ng, j, hj, hg⟩
  refine ⟨norm_pos_iff.mp (ng.symm ▸ hn), _, fun u => ?_, eq⟩
  have hz : eval x t = 0 := by
    change reading t x = _
    rw [te, pin_self]
  apply (u.map (eval x)).ne_zero
  rw [map_pow, hz, zero_pow pos.ne']

end OAI.NumberTheory.Langlands.Near
