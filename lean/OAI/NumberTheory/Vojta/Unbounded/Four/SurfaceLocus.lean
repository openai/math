module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorTheory
public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Places
public import OAI.NumberTheory.Vojta.Unbounded.Four.RationalEquation
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Extracting the smallest locus

Having per-curve criteria and some admissible equation:

* Every bad curve must be a factor by minimality. Thus there are
  only finitely many, of bounded degree.
* Conversely the admissible exception can be reduced to bad curves,
  by the per-good-curve estimates on its other components.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open MvPolynomial

attribute [local instance] functionFieldTheory

variable {c : ℝ}

private lemma nonzero (hf : (bad c).Finite) : equation c ≠ 0 := by
  rw [equation, finprod_mem_eq_finite_toFinset_prod _ hf, Finset.prod_ne_zero_iff]
  intro p hp
  obtain ⟨s, _, rfl⟩ := hf.mem_toFinset.mp hp
  exact s.valid.irr.ne_zero

private lemma union_eq (hf : (bad c).Finite) : exceptional c = locus (equation c) := by
  ext x
  simp [exceptional, locus, equation, finprod_mem_eq_finite_toFinset_prod _ hf,
    Finset.prod_eq_zero_iff]

/-- The test characterizes inclusion of a curve in the locus. -/
public lemma Smallest.locus_subset_iff (h : Smallest c) (s : Curve) :
    locus s.poly ⊆ exceptional c ↔ Box c s := by
  refine ⟨fun he => ?_, exceptional_mk⟩
  rw [h.union_eq] at he
  have hd := Curve.dvd_of_locus_subset s he
  rw [equation, finprod_mem_eq_finite_toFinset_prod _ h.finite,
    s.valid.irr.prime.dvd_finsetProd_iff] at hd
  obtain ⟨p, hp, hd⟩ := hd
  obtain ⟨t, ht, rfl⟩ := h.finite.mem_toFinset.mp hp
  rwa [Curve.eq_of_associated (s.valid.irr.associated_of_dvd t.valid.irr hd)]

namespace Criterion

variable (h : Criterion c) {p : Poly}
include h

private lemma covering (e : Estimate c (locus p)ᶜ) {s : Curve} (hs : Box c s) :
    s.poly ∣ p :=
  Curve.dvd_of_locus_subset s ((exceptional_mk hs).trans (h.minimal (closed_locus p) e))

public lemma bound (hp : p ≠ 0) (e : Estimate c (locus p)ᶜ) {q : Poly} (hq : q ∈ bad c) :
    q.totalDegree ≤ p.totalDegree := by
  obtain ⟨s, hs, rfl⟩ := hq
  exact totalDegree_le_of_dvd_of_isDomain (h.covering e hs) hp

open UniqueFactorizationMonoid in
private lemma finite (hp : p ≠ 0) (e : Estimate c (locus p)ᶜ) :
    (bad c).Finite := by
  apply Set.Finite.of_finite_image (f := Associates.mk)
  · apply ((factors p).finite_toSet.image Associates.mk).subset
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨q, hq, hsq⟩ := exists_mem_factors_of_dvd hp s.valid.irr (h.covering e hs)
    exact ⟨q, hq, Associates.mk_eq_mk_iff_associated.mpr hsq.symm⟩
  · rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩ hst
    rw [Curve.eq_of_associated (Associates.mk_eq_mk_iff_associated.mp hst)]

private lemma extend_irred (hp : Irreducible p) :
    Estimate c (locus p \ exceptional c) := by
  rcases (locus p \ exceptional c).eq_empty_or_nonempty with hem | ⟨x, hx, hx'⟩
  · rw [hem]; exact .empty
  obtain ⟨s, hs⟩ := exists_curve hp ⟨_, hx⟩
  have hle : locus p ⊆ locus s.poly := locus_subset_of_dvd hs.dvd
  exact (h.good s (fun hb => hx' (exceptional_mk hb (hle hx)))).subset
    (fun _ hy => hle hy.1)

private lemma extend (hp : p ≠ 0) :
    Estimate c (locus p \ exceptional c) := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit p hu =>
    exact Estimate.empty.subset fun x hx => ((hu.map (eval x)).ne_zero hx.1.2).elim
  | mul q p hq hi ih =>
    apply ((h.extend_irred hi).union (ih hq)).subset
    rintro x ⟨⟨hx, he⟩, hg⟩
    rw [map_mul, mul_eq_zero] at he
    exact he.imp (fun e => ⟨⟨hx, e⟩, hg⟩) (fun e => ⟨⟨hx, e⟩, hg⟩)

open Classical in
/-- Main property at c. -/
public theorem smallest (hc : 0 ≤ c) (hp : p ≠ 0) (e : Estimate c (locus p)ᶜ) :
    Smallest c :=
  let hf := h.finite hp e
  { finite := hf
    nonzero := nonzero hf
    union_eq := union_eq hf
    rational := h.rational hc hf
    closed := by rw [union_eq hf]; exact closed_locus _
    proper := by rw [union_eq hf]; exact avoiding (nonzero hf)
    no_isolated := h.no_isolated
    upper := (e.union (h.extend hp)).subset fun x hx =>
      if he : x ∈ locus p then .inr ⟨he, hx⟩ else .inl he
    minimal := fun _ => h.minimal
    good := h.good
    forced := h.forced }

end Criterion

end OAI.NumberTheory.Vojta.Unbounded.Four
