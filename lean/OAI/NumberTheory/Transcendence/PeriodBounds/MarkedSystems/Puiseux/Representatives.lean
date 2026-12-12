module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Extraction

/-!
# Changing the denominators of Puiseux branch representatives
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open LaurentSeries

variable {A B : Type} [CommRing A] [CommRing B] {s t : Setting A}
variable {f g : B →+* ℂ⸨X⸩} {e d : ℕ+} {u : B →+* ℂ} {r : ℝ}

/-- The same Puiseux solution, via denominator product. -/
def Same (e : ℕ+) (f : B →+* ℂ⸨X⸩) (d : ℕ+) (g : B →+* ℂ⸨X⸩) : Prop :=
  ∀ b, expand d (f b) = expand e (g b)

lemma Same.refl (e : ℕ+) (f : B →+* ℂ⸨X⸩) : Same e f e f := fun _ => rfl

lemma Same.symm (h : Same e f d g) : Same d g e f := fun b => (h b).symm

lemma Same.trans {j k} (h : Same e f d g) (t : Same d g j k) : Same e f j k := by
  intro b
  have comm (e d) (v : ℂ⸨X⸩) : expand e (expand d v) = expand d (expand e v) := by
    rw [← expand_mul, mul_comm, expand_mul]
  apply expand_injective d
  rw [comm,h,comm,t,comm]

lemma Same.eq (h : Same e f e g) : f = g :=
  RingHom.ext fun b => expand_injective e (h b)

lemma same_map_iff (σ : ℂ →+* ℂ) :
    Same e ((mapHom σ).comp f) d ((mapHom σ).comp g) ↔ Same e f d g := by
  simp_rw [Same, RingHom.comp_apply, ← mapHom_expand, (mapHom σ).injective.eq_iff]

/-- Move to denominator d*e by expanding by d. -/
def deepen (d : ℕ+) (f : B →+* ℂ⸨X⸩) : B →+* ℂ⸨X⸩ := (expand d).toRingHom.comp f

lemma same_deepen (d e : ℕ+) (f : B →+* ℂ⸨X⸩) : Same e f (d*e) (deepen d f) :=
  fun b => by change expand (d*e) _ = expand e (expand d _); rw [mul_comm, expand_mul]

lemma Branch.deepen [Algebra A B] (h : Branch s e f) (d : ℕ+) :
    Branch s (d*e) (deepen d f) := by
  intro a
  change expand d (f _) = _
  rw [h, expand_mul]

lemma Emits.move (hu : Emits s e f u) (h : Same e f d g) : Emits s d g u := by
  intro b
  rw [← q_div_pow _ e, ← hasSumAt_expand, ← h, hasSumAt_expand,
    div_right_comm, q_div_pow]
  exact hu b

lemma Ready.move (hr : 0 < r) (hf : Ready f (rootRad r e)) (h : Same e f d g) :
    Ready g (rootRad r d) := by
  intro b
  let R := rootRad (rootRad r e) d
  have i : R ^ (d : ℕ) = rootRad r e :=
    Real.rpow_inv_natCast_pow (rootRad_pos hr e).le d.pos.ne'
  have j : R ^ (e : ℕ) = rootRad r d := by
    unfold R rootRad
    rw [← Real.rpow_mul hr.le, mul_comm, Real.rpow_mul hr.le]
    exact Real.rpow_inv_natCast_pow (rootRad_pos hr d).le e.pos.ne'
  rw [← i] at hf
  have z := Represents.expand (hf b)
  rw [h] at z
  rw [← j]
  exact z.of_expand (rootRad_pos (rootRad_pos hr e) d).le

lemma Emits.over [Algebra A B] {x : A →+* ℂ} (hu : Emits s e f u)
    (hf : Branch s e f) (hx : s.Reports x) (a : A) :
    u (algebraMap A B a) = x a := by
  apply (hu _).unique
  rw [hf, hasSumAt_expand, q_div_pow]
  exact hx.sum _

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
