module

public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Turn
import OAI.NumberTheory.Langlands.LatticeModifications.CrownTwilight

/-! Comparing pins, with the associated polynomial calculation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Opera

open FieldSetup Scope.Quake
open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p}

open Polynomial

lemma mul_power_dvd {A : Type} [CommSemiring A]
    (t : A) {m n : WithTop ℕ+} (h : m ≤ n) :
    Precision.power t m ∣ Precision.power t n := by
  cases n with
  | top => exact dvd_zero _
  | coe n =>
    cases m with
    | top => simp at h
    | coe m =>
      have : (m : ℕ) ≤ n := (WithTop.coe_le_coe.mp h : m ≤ n)
      exact pow_dvd_pow t this

lemma evalAt_X {G : Ground} (K : FieldOver G) (t : unitBall K.K) :
    K.evalAt t X = t := by simp [FieldOver.evalAt]

lemma power_dvd_iff (s : Sunset l) (m : WithTop ℕ+) (x : l.ground.k[X]) :
    Precision.power s.t m ∣ l.field.evalAt s.t x ↔ Precision.power X m ∣ x := by
  cases m with
  | top =>
    change 0 ∣ _ ↔ 0 ∣ _
    rw [zero_dvd_iff, zero_dvd_iff]
    exact map_eq_zero_iff _ (l.field.evalAt_injective s.small s.nonzero)
  | coe m =>
    change s.t ^ m.val ∣ _ ↔ X ^ m.val ∣ _
    constructor
    · rintro ⟨z,e⟩
      apply X_pow_dvd_iff.mpr
      intro i lt
      induction i using Nat.strong_induction_on with
      | h i ih =>
        by_contra hn
        have a := l.field.norm_evalAt s.small
          (X_pow_dvd_iff.mpr fun j le => ih j le (le.trans lt)) hn
        rw [e, norm_mul, norm_pow] at a
        have b : ‖s.t‖ ^ i ≤ ‖s.t‖ ^ m.val := by
          rw [← a]
          exact mul_le_of_le_one_right (by positivity) z.property
        exact (pow_right_strictAnti₀ (norm_pos_iff.mpr s.nonzero) s.small lt).not_ge b
    · rintro ⟨z,rfl⟩
      rw [map_mul, map_pow, evalAt_X]
      exact dvd_mul_right ..

namespace Pin

variable {s : Sunset l} {z : StringTag p} {P Q : Pin l}

def Reads (s : Sunset l) (z : StringTag p) (x : unitBall l.field.K) :=
  z.α = p - WittVector.teichmuller p x ∧ ‖x‖ ≤ ‖s.t‖

lemma fits_iff :
    P.Fits s z ↔
      ∃ x : unitBall l.field.K, z.α = p - WittVector.teichmuller p x ∧
        Precision.power s.t P.N ∣ x - l.field.evalAt s.t P.q := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨l.field.evalAt s.t P.q + _, h, e, ?_⟩
    abel
  · rintro ⟨x,h,e,a⟩
    refine ⟨e, ?_⟩
    have b := sub_eq_iff_eq_add'.mp a
    rwa [b] at h

lemma Fits.rel (a : P.Fits s z) (le : Q.N ≤ P.N) :
    Q.Fits s z ↔ Precision.power X Q.N ∣ P.q - Q.q := by
  rw [← power_dvd_iff s, map_sub, fits_iff]
  obtain ⟨x,h,e⟩ := fits_iff.mp a
  have d := (mul_power_dvd s.t le).trans e
  constructor
  · rintro ⟨y,g,f⟩
    have he := congrArg (fun w => w.coeff 0) (h.symm.trans g)
    have eq : -x = -y := by
      rw [← l.field.coeff0_adjust x, ← l.field.coeff0_adjust y]; exact he
    obtain rfl := neg_injective eq
    simpa using dvd_sub f d
  · exact fun f => ⟨x,h, by simpa using dvd_add d f⟩

def pale (l : S.Scope p) : Pin l :=
  ⟨0, by rw [eval_zero], ↑(1 : ℕ+)⟩

theorem one_le (m : WithTop ℕ+) : (↑(1 : ℕ+) : WithTop ℕ+) ≤ m := by
  cases m with
  | top => exact le_top
  | coe n => exact WithTop.coe_le_coe.mpr n.pos

lemma Fits.pale (a : P.Fits s z) : (pale l).Fits s z := by
  rw [a.rel (one_le _ : (Pin.pale l).N ≤ P.N)]
  change X ^ 1 ∣ P.q - 0
  rw [sub_zero, pow_one]
  simpa using dvd_iff_isRoot.mpr P.vanish

lemma fits_pale :
    (pale l).Fits s z ↔ ∃ x, Reads s z x := by
  rw [fits_iff]
  change (∃ x : unitBall l.field.K, _ ∧ s.t ^ 1 ∣ x - l.field.evalAt s.t 0) ↔ _
  simp only [map_zero, sub_zero, pow_one]
  have le (x : unitBall l.field.K) : s.t ∣ x ↔ ‖x‖ ≤ ‖s.t‖ := by
    constructor
    · rintro ⟨y,rfl⟩
      rw [norm_mul]
      exact mul_le_of_le_one_right (by positivity) y.property
    · intro h
      have hn : s.t.val ≠ 0 := fun e => s.nonzero (Subtype.ext e)
      refine ⟨⟨x.val / s.t.val, ?_⟩, Subtype.ext ?_⟩
      · change ‖_ / _‖ ≤ 1
        rwa [norm_div, div_le_one (norm_pos_iff.mpr hn)]
      · exact (mul_div_cancel₀ _ hn).symm
  simp only [Reads, le]

def facsimile (s : Sunset l) (z : StringTag p) : Pin l :=
  ⟨s.polynomial z,s.zero z,⊤⟩

lemma tagged_of_exact (a : P.Fits s z) (n : P.N = ⊤) : s.Tagged z P.q := by
  obtain ⟨e,h⟩ := a
  rw [n] at h
  change z.α = p - WittVector.teichmuller p (_ + 0 * e) at h
  rw [zero_mul, add_zero] at h
  exact ⟨P.vanish,h⟩

lemma fits_facsimile : (facsimile s z).Fits s z ↔ s.Taggable z := by
  constructor
  · intro h
    exact ⟨_,tagged_of_exact h rfl⟩
  · intro h
    refine ⟨0, ?_⟩
    rw [mul_zero, add_zero]
    exact h.tagged.2

end Pin
end Opera
end OAI.NumberTheory.Langlands.LatticeModifications
