module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumCore
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Scopes abundant, even tied to evaluations

An aid for interpreting arithmetic results at every scope and
every evaluation. In particular the geometric embedding may be
chosen from the very evaluation and tower in the physical pod;
compare the scopes used in P5 (Motion.Scope). Large p, uniform
cutoff depending only on the geometric setup. No claim about
which scope conditions other, higher layers may need.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun]

namespace Vestibule
variable (W : Vestibule S)

abbrev sector (p : Nat.Primes) (e : (W.B.prime p).Eval) : AbovePrime S.E p :=
  ⟨W.B.sector p e S.split, W.B.p_sector ..⟩

/-- Every place above p occurs (positive probability). -/
theorem sector_surjective (p : Nat.Primes) : Function.Surjective (W.sector p) := by
  intro v
  have h := W.B.prob_sector p (F := S.split) v.val v.property
  have pos := h.symm ▸ (Place.weight_pos (Place.finite v.val))
  obtain ⟨e, he⟩ : {e | W.B.sector p e S.split = v.val}.Nonempty := by
    by_contra! hempty
    simp [hempty] at pos
  exact ⟨e, Subtype.ext he⟩

abbrev skylineScope (p : Nat.Primes) (e : (W.B.prime p).Eval) (h : Nonempty (S.Scope p)) :
    S.Scope p :=
  { Classical.choice h with
    v := W.sector p e
    τ := W.P.cast S.split (W.sector p e)
    norm := W.P.norm_cast S.split _ }

end Vestibule

omit [HaveSun] in
private theorem no_disc {p : Nat.Primes} (h : (NumberField.discr F).natAbs < p.val) :
    ¬ (p.val : ℤ) ∣ NumberField.discr F := by
  intro dvd
  have dvd' : p.val ∣ (NumberField.discr F).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr dvd
  exact h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)) dvd')

omit [HaveSun] in
theorem FieldSetup.skyline_ok (S : FieldSetup F) :
    ∃ M, ∀ p : Nat.Primes, M < p.val → S.Strong p ∧ _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.PrimeOK F S.E S.conductor p := by
  refine ⟨5 + S.conductor + (NumberField.discr F).natAbs + (NumberField.discr S.E).natAbs +
    S.spanCost ^ 64, ?_⟩
  intro p hp
  have level : ¬ p.val ∣ S.conductor :=
    fun h => (show S.conductor < p.val by omega).not_ge (Nat.le_of_dvd S.hb h)
  exact ⟨by unfold Strong; omega, by omega, level, no_disc (by omega), no_disc (by omega)⟩

theorem FieldSetup.skyline (S : FieldSetup F) :
    ∃ M, ∀ p : Nat.Primes, M < p.val →
      S.Strong p ∧
        ∀ (W : Vestibule S) (e : (W.B.prime p).Eval), ∃ l : S.Scope p,
          l.v = W.sector p e ∧ l.τ = W.P.cast S.split (W.sector p e) := by
  obtain ⟨M, h⟩ := S.skyline_ok
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp S.clock.auxCap.val)
  refine ⟨M + N, ?_⟩
  intro p hp
  obtain ⟨hs, q⟩ := h p (by omega)
  have cap : S.clock.auxCap.val ≤ Real.log p.val :=
    (Real.le_log_iff_exp_le (by exact_mod_cast p.prop.pos)).mpr
      (hN.le.trans (by exact_mod_cast show N ≤ p.val by omega))
  refine ⟨hs, fun W e => ?_⟩
  exact ⟨⟨W.sector p e, _, W.P.norm_cast S.split _,
    q.large, q.level, q.discF, q.discE, cap⟩, rfl, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications
