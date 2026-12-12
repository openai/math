module

import all OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Gap
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Gap

/-!
# A low-bit elimination lemma

Reuses Sidereal Gate (hence import-all; including private lemma for
transfer on algebraic coefficients). Over = root of a low-cost
equation over the parameters. Trick for showing this property passes
to polynomial values:

Suppose no low-cost polynomial with integer coefficients vanishes on
the parameters and y. Adjoin z **near y** to the parameters. By
finiteness we have bounds on norms above and below for the (nonzero)
polynomials of low cost on that extended parameter list; uniform in a
neighborhood! Gate transfer supplies a gap even for low-cost polynomial
expressions in roots over these parameters. In particular for
the graph polynomial, varying y to z in its argument.

Includes modifications of parts of Sidereal.Transfer. fin_fits:
cf. CurvePeriods.Approx.Height finite_supNorm_le.
-/

namespace OAI.NumberTheory.Transcendence.PeriodLemmas.Branch

open Arith Elim Dioph Filter Topology Real MvPolynomial
open OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

variable {ι κ : Type} [Finite ι] [Finite κ]

private lemma fin_fits (d : ℝ) : Finite {p : MvPolynomial ι ℤ | Fits d p} := by
  let S := {e : ι →₀ ℕ | Finsupp.degree e ≤ ⌊d⌋₊}
  have : Finite S := Finsupp.finite_of_degree_le _
  have : Finite (Metric.closedBall (0 : ℤ) (exp d)) :=
    (isCompact_closedBall (0 : ℤ) (exp d)).finite_of_discrete
  refine Finite.of_injective (β := S → Metric.closedBall (0 : ℤ) (exp d))
    (fun p e => ⟨p.1.coeff e, by simpa using p.2.coeff e⟩) ?_
  intro p q h
  apply Subtype.ext
  ext e
  by_cases he : e ∈ S
  · exact congrArg Subtype.val (congrFun h ⟨e, he⟩)
  have z (p : {p : MvPolynomial ι ℤ | Fits d p}) : p.1.coeff e = 0 := by
    by_contra hn
    apply he
    exact Nat.le_floor ((Nat.cast_le.mpr
      (le_totalDegree (mem_support_iff.mpr hn))).trans p.2.deg)
  exact (z p).trans (z q).symm

variable {a : ι → ℂ} {d : ℝ}

private lemma uniform {y : ℂ} (h : ¬ Over a d y) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ z in 𝓝 y, Gap (snoc a z) d M ∧ Cap (snoc a z) d M := by
  let S := {p : MvPolynomial (Option ι) ℤ | Fits d p}
  have : Finite S := fin_fits d
  have each (p : S) : ∀ᶠ M in atTop, ∀ᶠ z in 𝓝 y,
      (p.1 ≠ 0 → exp (-M) ≤ ‖aeval (snoc a z) p.1‖) ∧ ‖aeval (snoc a z) p.1‖ ≤ exp M := by
    by_cases hz : p.1 = 0
    · simp [hz, (exp_pos _).le]
    let P := atTuple a p.1
    have ne : P.eval y ≠ 0 := fun e => h ⟨_, hz, p.2, e⟩
    filter_upwards [
      tendsto_exp_neg_atTop_nhds_zero.eventually
        (gt_mem_nhds (norm_pos_iff.mpr ne)),
      tendsto_exp_atTop.eventually (eventually_gt_atTop ‖P.eval y‖)] with M h₁ h₂
    filter_upwards [P.continuous.norm.continuousAt.eventually
      (Icc_mem_nhds h₁ h₂)] with z hz'
    rw [← eval_atTuple]
    exact ⟨fun _ => hz'.1, hz'.2⟩
  obtain ⟨M, ge, all⟩ := ((eventually_ge_atTop 1).and (eventually_all.mpr each)).exists
  refine ⟨M, ge, (eventually_all.mpr all).mono fun z hz => ⟨?_, ?_⟩⟩
  · intro p ne f; exact (hz ⟨_, f⟩).1 ne
  · intro p f; exact (hz ⟨_, f⟩).2

-- Fits renaming as in Transfer/RecurrentGap.reindex
omit [Finite ι] in
private lemma extend (z : ℂ) {b} (hb : Over a d b) : Over (snoc a z) d b := by
  obtain ⟨p, ne, f, h⟩ := hb
  let r : Option ι → Option (Option ι) := Option.map some
  have hr : Function.Injective r := Option.map_injective (Option.some_injective _)
  refine ⟨rename r p, (map_ne_zero_iff _ (rename_injective _ hr)).mpr ne,
    ⟨(Nat.cast_le.mpr (totalDegree_rename_le ..)).trans f.deg, ?_⟩, ?_⟩
  · intro e
    change ‖(AddMonoidAlgebra.coeff (rename r p)) e‖ ≤ exp d
    by_cases he : e ∈ Set.range (Finsupp.mapDomain r)
    · obtain ⟨j, rfl⟩ := he
      rw [coeff_rename_mapDomain r hr]
      exact f.coeff j
    rw [coeff_rename_eq_zero _ _ _ (fun j h ↦ (he ⟨j, h⟩).elim), norm_zero]
    exact (exp_pos _).le
  · rw [atTuple_rename]; exact h

public lemma over_rule (large : (Nat.card (Option ι) : ℝ) + Nat.card (Option κ) + 2 ≤ d)
    {b : κ → ℂ} (hb : ∀ i, Over a d (b i)) {y : ℂ}
    {p : MvPolynomial (Option κ) (algebraicClosure ℚ ℂ)} (hp : MvSize d d d p)
    (eq : ∀ z, aeval (snoc b z) p = z - y) :
    Over a (d ^ cost (Nat.card (Option κ))) y := by
  by_contra h
  obtain ⟨M, ge, good⟩ := uniform h
  let M' := 3 ^ (Nat.card (Option κ) + 1) * M
  obtain ⟨z, ⟨⟨gl, cap⟩, close⟩, ne⟩ := (eventually_nhdsWithin_iff.mpr
    ((good.and (Metric.eventually_nhds_iff.mpr ⟨_, exp_pos (-M'), fun _ h => h⟩)).mono
      fun _ h (hne : _ ∈ ({y} : Set ℂ)ᶜ) => And.intro h hne)).exists
  have G : Gate (snoc a z) _ _ d M' (Nat.card (Option κ)) :=
    ⟨gl, cap, ge, large, le_rfl, le_rfl⟩
  have all (j : Option κ) : Over (snoc a z) d (snoc b z j) := by
    cases j
    · exact Over.base G.one none
    · exact extend _ (hb _)
  -- as in Gate.transfer, but for algebraic coefficients
  have bi : Bi (snoc b z) d d d M' :=
    Bi.of_surj (Finite.equivFin (Option κ)).symm.surjective (G.traverse fun _ => all _)
  have l := bi hp
  rw [eq] at l
  rw [dist_eq_norm] at close
  exact close.not_ge ((log_bounds (sub_ne_zero.mpr ne)).mp (l (sub_ne_zero.mpr ne))).1

/-- Closure under polynomial evaluation. -/
public lemma over_eval (large : (Nat.card ι : ℝ) + Nat.card κ + 2 ≤ d)
    {b : κ → ℂ} (hb : ∀ i, Over a d (b i))
    {p : MvPolynomial κ (algebraicClosure ℚ ℂ)} (hp : MvSize d d d p) :
    Over a ((2*d) ^ cost (Nat.card (Option κ))) (aeval b p) := by
  have : 2 ≤ d := (le_add_of_nonneg_left (by positivity)).trans large
  have one : 1 ≤ d := one_le_two.trans this
  have le : d ≤ 2*d := by linarith
  refine over_rule ?_ (fun i => (hb i).inc le)
    ((var_sub (hp.rename (Option.some_injective _)) one one none).mono le le le_rfl) ?_
  · cases nonempty_fintype ι; cases nonempty_fintype κ
    simp only [Nat.card_eq_fintype_card, Fintype.card_option] at large ⊢
    push_cast
    linarith
  · intro z
    rw [map_sub, aeval_X, aeval_rename]
    rfl

public lemma over_integer (large : (Nat.card ι : ℝ) + Nat.card κ + 2 ≤ d)
    {b : κ → ℂ} (hb : ∀ i, Over a d (b i)) {p} (hp : Fits d p) :
    Over a ((2*d) ^ cost (Nat.card (Option κ))) (aeval b p) := by
  have : 1 ≤ d := one_le_two.trans ((le_add_of_nonneg_left (by positivity)).trans large)
  simpa only [aeval_map_algebraMap] using over_eval large hb (hp.as_algebraic this)

end OAI.NumberTheory.Transcendence.PeriodLemmas.Branch
