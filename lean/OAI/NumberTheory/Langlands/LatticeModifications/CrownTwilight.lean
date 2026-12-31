module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sunset
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting

/-! Polynomial exactness of a Sunset: literal authority when the quake is Divided. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

open Polynomial

namespace Wall.FieldOver

variable {G : Ground} (K : FieldOver G) {t : unitBall K.K}
  (ht : ‖t‖ < 1)
include ht

theorem residue_evalAt (x : G.k[X]) :
    K.residue (K.evalAt t x) = x.eval 0 := by
  have e : K.residue.comp (K.evalAt t) = aeval 0 := by
    ext
    simp only [AlgHom.coe_comp, Function.comp_apply, evalAt, aeval_X]
    exact (K.residue_eq_zero).mpr ht
  change (K.residue.comp (K.evalAt t)) x = _
  rw [e]
  rfl

theorem norm_evalAt {x : G.k[X]} {e : ℕ} (h : X ^ e ∣ x) (a : x.coeff e ≠ 0) :
    ‖K.evalAt t x‖ = ‖t‖ ^ e := by
  obtain ⟨r,rfl⟩ := h
  have hr : ‖K.evalAt t r‖ = 1 := by
    apply le_antisymm (K.evalAt t r).property
    apply le_of_not_gt
    rw [← K.residue_eq_zero, residue_evalAt _ ht]
    simpa only [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
      using a
  rw [map_mul, map_pow, norm_mul, norm_pow, hr, mul_one]
  simp [evalAt]

theorem evalAt_injective (ht0 : t ≠ 0) : Function.Injective (K.evalAt t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  ext e
  rw [coeff_zero]
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_contra hn
    have := K.norm_evalAt ht (X_pow_dvd_iff.mpr ih) hn
    rw [h, norm_zero] at this
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ht0) this.symm

theorem locate_split {x y : G.k[X]}
    (hx : x.eval 0 = 0) (hy : y.eval 0 = 0)
    (h : ‖K.evalAt t x‖ ≠ ‖K.evalAt t y‖) :
    ∃ e : ℕ+, X ^ e.1 ∣ x ∧ X ^ e.1 ∣ y ∧ x.coeff e ≠ y.coeff e := by
  by_contra! hn
  have b (e) : x.coeff e = 0 ∧ y.coeff e = 0 := by
    induction e using Nat.strong_induction_on with
    | h e ih =>
      rcases Nat.eq_zero_or_pos e with rfl|he
      · exact ⟨(coeff_zero_eq_eval_zero _).trans hx, (coeff_zero_eq_eval_zero _).trans hy⟩
      have xd : X ^ e ∣ x := X_pow_dvd_iff.mpr fun _ h => (ih _ h).1
      have yd : X ^ e ∣ y := X_pow_dvd_iff.mpr fun _ h => (ih _ h).2
      have q : x.coeff e = y.coeff e := hn ⟨e,he⟩ xd yd
      by_cases a : x.coeff e = 0
      · exact ⟨a,q.symm.trans a⟩
      rw [K.norm_evalAt ht xd a, K.norm_evalAt ht yd (q ▸ a)] at h
      exact False.elim (h rfl)
  have : x = y := Polynomial.ext fun e => (b e).1.trans (b e).2.symm
  exact h (by rw [this])

omit ht in
theorem coeff0_adjust (x : unitBall K.K) :
    ((G.p : WittVector G.p (unitBall K.K)) - WittVector.teichmuller G.p x).coeff 0 = -x := by
  rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.coeff_p_zero, WittVector.teichmuller_coeff_zero,
    zero_sub]

end Wall.FieldOver

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

namespace Sunset

variable {l : S.Scope p} {s : Sunset l} {z : StringTag p} {x : l.ground.k[X]}

theorem Tagged.coeff0 (h : s.Tagged z x) :
    z.α.coeff 0 = -l.field.evalAt s.t x := by
  rw [h.2]
  exact l.field.coeff0_adjust _

theorem Tagged.polynomial (h : s.Tagged z x) :
    s.polynomial z = x :=
  l.field.evalAt_injective s.small s.nonzero <| neg_injective <|
    (Taggable.tagged ⟨x,h⟩).coeff0.symm.trans h.coeff0

theorem Fits.opens {q : l.Quake} (h : s.Fits q) (hd : q.Divided)
    (hq : q.SoundWave) : (s.diadem q hq).Opens := by
  intro _
  rcases hd with hd|⟨i,j,adj,ne⟩
  · exact Or.inl hd
  right
  rw [(h _).tagged.coeff0, (h _).tagged.coeff0, norm_neg, norm_neg] at ne
  obtain ⟨e,a,b,c⟩ := l.field.locate_split s.small (s.zero _) (s.zero _) ne
  exact ⟨i,j,e,adj,a,b,c,(fun _ h => by cases h), fun _ h => by cases h⟩

end Sunset

end OAI.NumberTheory.Langlands.LatticeModifications
