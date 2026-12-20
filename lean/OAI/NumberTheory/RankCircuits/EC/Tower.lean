module
public import OAI.NumberTheory.RankCircuits.EC.Inertia

/-!
# The fields for jobs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Base

def inflate (E : Base) (D : ℕ) (h : E.C ≤ D) : Base :=
  { E with
    C := D
    C_large := E.C_large.trans h
    C_dom := E.C_dom.trans h
    bad_le := fun p hp => (E.bad_le p hp).trans h
    dense := fun v =>
      let ⟨P,hp,d⟩ := E.dense v
      ⟨P,hp,d.trans (by exact_mod_cast h)⟩
    sep := fun p hp g P ne ht =>
      (one_div_le_one_div_of_le (by exact_mod_cast E.C_pos)
        (by exact_mod_cast h)).trans (E.sep p hp g P ne ht) }

namespace Tune

variable {E : Base} {ι : Type} [Finite ι] (T : Tune E ι)
include T

lemma adequate_exists :
    ∃ D, ∃ h : E.C ≤ D, ∀ k, ∃ S, Adequate (E.inflate D h) k S := by
  let n := 32 * E.ℓ
  let r := 256 + E.ℓ
  let a := (E.Fix n).index
  let D := a * (E.C + r * rate ι)
  have hD : E.C + r * rate ι ≤ D :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (T.finite_index n))
  refine ⟨D,(Nat.le_add_right ..).trans hD, ?_⟩
  intro k
  let N := n * E.ℓ ^ (k*r)
  have lev : E.level (fullLevel E k) ≤ E.level N := E.level_mono
    (mul_dvd_mul (dvd_mul_right ..) (by rw [pow_mul]; gcongr; dsimp [r]; omega))

  obtain ⟨nf,gal,deg⟩ := T.arithmetic N
  refine ⟨E.field N, {
    nf := nf
    gal := gal
    unr := ?_
    degree := ?_
    roots := ?_
    root := E.in_field .root
    x := fun _ hp => E.in_field (.x _ (lev hp))
    y := fun _ hp => E.in_field (.y _ (lev hp))
    sigma := ?_
    phase := fun _ _ h h' => T.phase_field (lev h) (lev h') }⟩
  · intro p hp
    have two := p.prop.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2)
        (lt_of_lt_of_le (by decide) (E.clean_large _ hp)))
    have cop := E.clean_coprime hp
    exact T.unr hp (((two.pow_right 5).mul_right cop).mul_right (cop.pow_right _))
  · rw [deg]
    change _ ∣ D * E.ℓ ^ (k*D)
    refine (T.growth (dvd_mul_left ..) _).trans (mul_dvd_mul (dvd_mul_right ..)
      (pow_dvd_pow _ ?_))
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_left ..).trans hD)
  · intro z hz
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one] at hz
    have h : orderOf z ∣ N := hz.trans (dvd_mul_left ..)
    exact E.in_field (.unity _ (orderOf_dvd_iff_pow_eq_one.mp
      (dvd_mul_of_dvd_left (dvd_pow h (by decide)) _)))
  · intro z hz
    change E.T.sigma z ∈ _
    rcases eq_or_ne (pr z) 0 with zero|ne
    · rw [(E.T.sigma_eq_zero _).mpr zero]; exact zero_mem _
    · rw [← E.T.lead_of_ne ne]; exact E.in_field (.lead _ (lev hz))

lemma exists_env :
    ∃ F : Env, F.a = E.a ∧ F.b = E.b ∧ F.r = E.r ∧ F.rad = E.rad := by
  obtain ⟨D,h,fields⟩ := T.adequate_exists
  choose sub adequate using fields
  exact ⟨⟨E.inflate D h,sub,fun k _ => adequate k⟩,rfl,rfl,rfl,rfl⟩

end Tune
end OAI.NumberTheory.RankCircuits.EC.Base
