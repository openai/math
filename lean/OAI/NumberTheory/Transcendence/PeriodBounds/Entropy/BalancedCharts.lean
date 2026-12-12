module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Balance


public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Repertoire

open OAI.NumberTheory.Transcendence.Schanuel.Compression (Scale Word words width_word)
open Compression OAI.NumberTheory.Transcendence.MixedTate.Interpolation Filter Topology
open scoped Alphabet

variable [Digit] {ι : Type} {S : Scale ι} {X Y Z : Type} [Alphabet X]

lemma charted (f : X → Y) (h : Balanced f) :
    ∃ (P : Cut X) (e : P.K ≃ Y), f = e ∘ P.key := by
  let j := f Classical.ofNonempty
  let D := {x // f x = j}
  let a (y) : {x // f x = y} ≃ D := Classical.choice (Finite.card_eq.mp (h y j))
  let e := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv a)
  have dims := (Nat.card_congr e).trans (Nat.card_prod _ _)
  let : Alphabet Y := Alphabet.of_dvd (Y := X) (by rw [dims]; exact dvd_mul_right ..)
  let : Alphabet D := Alphabet.of_dvd (Y := X) (by rw [dims]; exact dvd_mul_left ..)
  exact ⟨{ K := Y, C := D, chart := e }, .refl Y, rfl⟩

variable (P Q : Cut X) (d : P.K → Q.K)

lemma classes (P : Cut X) : (unif X).map P.key = unif P.K := by
  change (unif X).map (fun x => (P.chart x).1) = _
  rw [← Law.map_map _ P.chart Prod.fst, map_unif, unif_prod, Law.map_fst_prod]

lemma skew_le : skew P Q d ≤ miss P Q d := by
  rw [skew, ← classes P, ← classes Q, Law.map_map]
  exact Law.TV_coupled ..

-- Moved in (modified) from HodgeBounds.AnnularComparison.BeamProof/divides,
-- itself having adapted the power gap step here.
lemma card_dvd_of_tv [Alphabet Y] (f : X → Y)
    (h : ((unif X).map f).TV (unif Y) < 1/2) :
    Nat.card Y ∣ Nat.card X := by
  have h' := lt_of_le_of_lt (Law.prob_sub_le_TV _ _ (· ∈ Set.range f)) h
  have one : ((unif X).map f).prob (· ∈ Set.range f) = 1 := by
    simp [Law.prob_map, Law.prob_eq]
  rw [one, prob_unif, sub_lt_comm,
    lt_div_iff₀ (by exact_mod_cast Alphabet.card_pos Y)] at h'
  change (1 - 1/2) * (Nat.card Y : ℝ) < (Nat.card (Set.range f) : ℝ) at h'
  have c : Nat.card Y < Nat.card X * 2 := by
    have hn : Nat.card Y < Nat.card (Set.range f) * 2 := by
      exact_mod_cast (show (Nat.card Y : ℝ) < (Nat.card (Set.range f) : ℝ) * 2 by linarith)
    exact hn.trans_le (Nat.mul_le_mul_right 2 (Nat.card_le_card_of_surjective _
      Set.rangeFactorization_surjective))
  obtain ⟨m', hm⟩ := Alphabet.card (X := X)
  obtain ⟨n, hn⟩ := Alphabet.card (X := Y)
  rw [hm, hn] at c ⊢
  apply pow_dvd_pow
  by_contra! k
  refine c.not_ge ((Nat.mul_le_mul_left _ Digit.prime.two_le).trans ?_)
  rw [← pow_succ]
  exact pow_le_pow_right₀ Digit.prime.one_lt.le k

lemma small_cell (h : miss P Q d < 1/2) : Nat.card Q.K ≤ Nat.card P.K :=
  Nat.le_of_dvd (Alphabet.card_pos _) (card_dvd_of_tv d ((skew_le P Q d).trans_lt h))

end OAI.NumberTheory.Transcendence.PeriodBounds.Repertoire
