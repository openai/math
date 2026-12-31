module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Setup
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.EulerFactor.Ghost

/-!
# Reading counts from the local zeta-factor identity

Recover the alternating trace identities for point counts, given the
cycle-product theorem. (Avoids needing intermediate results of the
primary proofs in addition to the final theorems.) Use ghosts (moments
of log derivative); pass from eventual coefficient equalities to
eventual moment equalities. Thus finiteness as well: all cycles of
degree dividing the moment number must be represented in a sufficiently
large partial product.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid

open Extensions

open Hasse EulerFactor Function Filter

open PowerSeries in
private theorem ghost_eq {f g : PowerSeries ℂ} {a b : ℕ → ℂ}
    (hf : Ghost f a) (hg : Ghost g b) (n : ℕ)
    (h : ∀ i ≤ n + 1, coeff i f = coeff i g) :
    a (n + 1) = b (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e : coeff n (derivative f) = coeff n (derivative g) := by
      rw [coeff_derivative, coeff_derivative, h _ le_rfl]
    rw [hf.diff, hg.diff, coeff_mul, coeff_mul,
      ← Finset.add_sum_erase _ _ (show (0, n) ∈ Finset.antidiagonal n by simp),
      ← Finset.add_sum_erase _ _ (show (0, n) ∈ Finset.antidiagonal n by simp)] at e

    simp only [coeff_mk, coeff_zero_eq_constantCoeff_apply, hf.constant, hg.constant, one_mul] at e
    refine add_right_cancel (e.trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_)))
    rintro ⟨i, j⟩ hmem
    simp at hmem
    dsimp only
    rw [h i (by omega), ih j (by omega) (fun k hk => h k (by omega))]

variable {α : Type*} {f : α → α} {n : ℕ}

open _root_.Polynomial

private abbrev PointsOf (f : α → α) := Σ _ : Unit, Cycle f

private theorem moments {Z : PowerSeries ℂ} {t : ℕ → ℂ} (hz : Ghost Z t)
    (h : FormalProduct (fun c : PointsOf f => 1 - X ^ c.2.degree) Z)
    (hn : n > 0) :
    ∀ᶠ S : Finset (PointsOf f) in atTop,
      (∑ c ∈ S, if c.2.degree ∣ n then (c.2.degree : ℂ) else 0) = t n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have one (c : PointsOf f) :
      Ghost (((1 - X ^ c.2.degree : Polynomial ℂ) : PowerSeries ℂ))⁻¹
        (fun i => if c.2.degree ∣ i then (c.2.degree : ℂ) else 0) := by
    simpa [show ∀ (p : Prop) [Decidable p] (z : ℂ), -(if p then -z else 0) =
      (if p then z else 0) by intro p _ z; split <;> simp] using (Ghost.binomial 1 c.2.pos).inv
  filter_upwards [(eventually_all_finite (Set.finite_Iic (k+1))).mpr (fun i _ => h i)] with S e
  exact ghost_eq (Ghost.prod one S) hz _ e

private theorem count_of {z : ℂ} (hn : n > 0)
    (h : ∀ᶠ S : Finset (PointsOf f) in atTop,
      (∑ c ∈ S, if c.2.degree ∣ n then (c.2.degree : ℂ) else 0) = z) :
    Finite {x // f^[n] x = x} ∧ (Nat.card {x // f^[n] x = x} : ℂ) = z := by
  classical
  obtain ⟨S, hS⟩ := eventually_atTop.mp h
  have e := hS S le_rfl
  let T := S.filter (fun c => c.2.degree ∣ n)
  have mem (c) : c ∈ T ↔ c.2.degree ∣ n := by
    refine Finset.mem_filter.trans (and_iff_right_of_imp ?_)
    intro d
    by_contra hn
    have a := hS (insert c S) (Finset.subset_insert ..)
    rw [Finset.sum_insert hn, ite_eq_left d, e] at a
    exact c.2.pos.ne' (by simpa using a)
  let g (p : Σ c : T, c.val.2.val) : {x // f^[n] x = x} :=
    ⟨p.2.val, isPeriodicPt_iff_minimalPeriod_dvd.mpr <|
      Cycle.degree_eq p.2.property ▸ (mem _).mp p.1.property⟩
  have hg : Bijective g := by
    constructor
    · rintro ⟨c, x, hx⟩ ⟨c', y, hy⟩ e
      have : x = y := congrArg Subtype.val e
      subst y
      have : c.val.snd = c'.val.snd := Subtype.ext <|
        (Cycle.range_eq hx).trans (Cycle.range_eq hy).symm
      have : c = c' := Subtype.ext (Sigma.ext (Subsingleton.elim ..) (heq_of_eq this))
      subst c'; rfl
    · rintro ⟨x, hx⟩
      let c : PointsOf f := ⟨(), _, x, minimalPeriod_pos_of_mem_periodicPts ⟨n, hn, hx⟩, rfl⟩
      have hcx : x ∈ c.2.val := ⟨0, rfl⟩
      have hc : c ∈ T := (mem c).mpr <|
        (Cycle.degree_eq hcx).symm ▸ isPeriodicPt_iff_minimalPeriod_dvd.mp hx
      exact ⟨⟨⟨c, hc⟩, x, hcx⟩, rfl⟩
  refine ⟨Finite.of_surjective g hg.2, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sigma, Nat.cast_sum]
  simp_rw [Cycle.card]
  rw [← Finset.sum_filter] at e
  exact (T.sum_attach (fun c => (c.snd.degree : ℂ))).trans e

theorem extract (p : ℕ → Polynomial ℂ) (r : ℕ → Multiset ℂ) (d : ℕ)
    (fac : ∀ i, p i = ((r i).map (fun z => 1 - C z * X)).prod)
    (h : FormalProduct (fun c : Σ _ : Unit, Cycle f => 1 - X ^ c.2.degree)
      (localZeta d p))
    (hn : n > 0) :
    Finite {x // f^[n] x = x} ∧
    (Nat.card {x // f^[n] x = x} : ℂ) =
      ∑ i ∈ Finset.range (2*d+1), (-1)^i * ((r i).map (· ^ n)).sum := by
  suffices g : Ghost (localZeta d p)
      (fun n => ∑ i ∈ Finset.range (2*d+1), (-1)^i * ((r i).map (· ^ n)).sum) from
    count_of hn (moments g h hn)
  refine Ghost.prod (a := fun i n => (-1)^i * ((r i).map (· ^ n)).sum) ?_ _
  intro i
  rw [fac]
  rcases Nat.even_or_odd i with e|e
  · rw [ite_eq_left e, e.neg_one_pow]
    simpa [Multiset.powerSum] using (Ghost.factors (r i) Nat.zero_lt_one).inv
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr e), e.neg_one_pow]
    simpa [Multiset.powerSum] using Ghost.factors (r i) Nat.zero_lt_one

end OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid
