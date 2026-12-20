module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Cut
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut

/-!
# Slanted cuts with controlled size

Following OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut; we need control in a regime of large
slope but alphabet size at most a constant times exp(abs slope).
-/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Real OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

public lemma vol_nonneg (X : Type) [Finite X] [Nonempty X] : 0 ≤ vol X :=
  log_nonneg (by exact_mod_cast Nat.card_pos (α:=X))


lemma level_bound {Q b : ℕ} (hb : b+1 ≤ Q) {s : ℝ}
    (h : vol (Level Q b) - vol (Level Q (b+1)) ≤ -s) :
    vol (Level Q (b+1)) ≤ exp (log Q - s) * log Q := by
  simp only [vol, Nat.card_eq_fintype_card, card_level] at h ⊢
  have hp : (0 : ℝ) < Q.choose (b+1) := by exact_mod_cast Nat.choose_pos hb
  have hp' : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos (by omega : b ≤ Q)
  refine (log_le_log hp (show _ ≤ (Q : ℝ) ^ (b+1) from by exact_mod_cast Nat.choose_le_pow ..)).trans ?_
  rw [log_pow]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast show 1 ≤ Q by omega))
  apply (log_le_iff_le_exp (by positivity)).mp
  have he : (Q.choose (b+1) : ℝ) * (b+1:ℕ) ≤ (Q.choose b : ℝ) * Q := by
    exact_mod_cast (Nat.choose_succ_right_eq Q b).le.trans
      (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have hh := log_le_log (mul_pos hp (by positivity)) he
  rw [log_mul hp.ne' (by positivity), log_mul hp'.ne' (by exact_mod_cast show Q ≠ 0 by omega)] at hh
  linarith only [h, hh]

/-- An exact cut at slant s. -/
public lemma slant {K X : Type} [Field K] (v : AbsoluteValue K ℝ) [Finite X] [Nonempty X]
    {s : ℝ} (h : |s| < vol X) :
    ∃ (Y R R' : Type) (_ : Fintype Y) (_ : Nonempty Y)
      (_ : Fintype R) (_ : Nonempty R) (_ : Fintype R') (_ : Nonempty R')
      (f : Cut v X Y R) (g : Cut v X Y R'),
      vol Y ≤ exp (vol X - |s|) * vol X ∧
      vol R ≤ vol Y + s ∧ vol R' ≤ vol Y - s ∧
      f.eval + g.eval ∘ flipY = tmul (wire X K) (wire Y K) := by
  classical
  let Q := Nat.card X
  let e : X ≃ Fin Q := Finite.equivFin X
  obtain ⟨b, hb, hp, hm⟩ := exists_level Q Nat.card_pos
    (show abs |s| < 1 * log Q from by rw [abs_abs, one_mul]; exact h)
  let Y := Level Q (b+1)
  let R := Level Q (b+2)
  let R' := Level Q b
  rw [one_mul] at hp hm
  have hv : vol Y ≤ exp (vol X - |s|) * vol X := level_bound (by omega) hm
  change vol R - vol Y ≤ _ at hp
  change vol R' - vol Y ≤ _ at hm
  have : Nonempty Y := nonempty_Level (by omega)
  have : Nonempty R := nonempty_Level hb
  have : Nonempty R' := nonempty_Level (by omega)
  let f : Cut v X Y R := ⟨fun i r k => create K (e i) k r,
    fun j t k => contract K (e j) t k,
    fun _ _ _ => v_create .., fun _ _ _ => v_contract ..⟩
  let g : Cut v X Y R' := ⟨fun i t k => create K (e i) t k,
    fun j r k => contract K (e j) k r,
    fun _ _ _ => v_create .., fun _ _ _ => v_contract ..⟩
  have he : f.eval + g.eval ∘ flipY = tmul (wire X K) (wire Y K) := by
    funext ⟨⟨i,j⟩,r,t⟩
    change (∑ k : R, create K (e i) k r * contract K (e j) t k) +
        (create (b:=b) K (e i) * contract (b:=b) K (e j)) t r = _
    simp_rw [mul_comm (create K (e i) _ r)]
    rw [← Matrix.mul_apply, ← Matrix.add_apply, anticommutator]
    by_cases hij : i = j
    · simp [hij, Matrix.one_apply, wire, eq_comm]
    · simp [hij, wire]
  rcases abs_choice s with hs|hs
  · exact ⟨Y, R, R', inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, f,g, hv, by linarith only [hp,hs], by linarith only [hm,hs], he⟩
  · refine ⟨Y, R', R, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, g,f, hv, by linarith only [hm,hs], by linarith only [hp,hs], ?_⟩
    funext ⟨q,r,t⟩
    rw [Pi.add_apply, add_comm]
    simpa [flipY, wire, eq_comm] using congrFun he (q,t,r)

end OAI.NumberTheory.RankCircuits.Geo
