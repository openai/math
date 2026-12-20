module

public import OAI.NumberTheory.ShaAV.Inf.Fraction
public import OAI.NumberTheory.ShaAV.PV.Product
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Pairing infinitesimal points

We can pair arbitrary infinitesimal points to a point on the Segre product. To see
that all the homogeneous identities hold there, evaluate in one slot at a time.
After the first-slot evaluation, some coefficients may be in the infinitesimal ring.
Expand these coefficients in a complex basis.

-/

@[expose] public section
noncomputable section

namespace SAV.PV.Inf

open MvPolynomial hiding X eval

variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p : X.Inf R)

/-- Evaluating a relation with coefficients in `R` between complex forms. -/
lemma vanish_sum {σ : Type*} (s : Finset σ) (r : σ → R) {d : ℕ}
    (f : σ → X → ℂ) (hf : ∀ j ∈ s, f j ∈ X.forms d)
    (h : ∀ x, ∑ j ∈ s, f j x • r j = 0) :
    ∑ j ∈ s, p.form d (f j) * r j = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ R
  let t := s.biUnion fun j => (b.repr (r j)).support
  have hr j (hj : j ∈ s) :
      ∑ i ∈ t, b.coord i (r j) • b i = r j := by
    have ht : (b.repr (r j)).support ⊆ t := fun _ hi => Finset.mem_biUnion.mpr ⟨j,hj,hi⟩
    exact (Finsupp.sum_of_support_subset _ ht (fun i c => c • b i) (by simp)).symm.trans
      (b.linearCombination_repr _)

  calc
    _ = ∑ j ∈ s, ∑ i ∈ t, p.form d (b.coord i (r j) • f j) * b i :=
      Finset.sum_congr rfl fun j hj => calc
        _ = ∑ i ∈ t, p.form d (f j) * (b.coord i (r j) • b i) := by
              rw [← Finset.mul_sum, hr _ hj]
        _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [p.form_smul _ (hf j hj), mul_smul_comm, smul_mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : ∑ j ∈ s, b.coord i (r j) • f j = 0 := by
        funext x
        have h' := congrArg (b.coord i) (h x)
        simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
          map_sum, map_smul, map_zero, smul_eq_mul, mul_comm] using h'
      rw [← Finset.sum_mul, ← p.form_sum s (fun j hj =>
        (X.forms d).smul_mem (b.coord i (r j)) (hf j hj)), hi, form_zero, zero_mul]

lemma transfer {σ : Type*} (i : σ → X.ι) (u : σ → R) {d : ℕ}
    {P : MvPolynomial σ ℂ} (hp : P.IsHomogeneous d)
    (h : ∀ x, aeval (fun j => algebraMap ℂ R (X.coord x (i j)) * u j) P = 0) :
    aeval (fun j => p.coord (i j) * u j) P = 0 := by
  let Q (m : σ →₀ ℕ) := rename i (monomial m (P.coeff m))
  have hq m (hm : m ∈ P.support) : (Q m).IsHomogeneous d :=
    (isHomogeneous_monomial _ (by
      rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hm))).rename_isHomogeneous
  let r (m : σ →₀ ℕ) := m.prod fun j n => u j ^ n
  have he (q : X.Inf R) :
      aeval (fun j => q.coord (i j) * u j) P =
        ∑ m ∈ P.support, q.form d (X.ev (Q m)) * r m := by
    nth_rw 1 [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [q.form_ev (hq m hm)]
    simp [Q, aeval_rename, aeval_monomial, r, mul_pow, Finsupp.prod,
      Finset.prod_mul_distrib, mul_assoc]
  rw [he]
  refine p.vanish_sum _ _ _ (fun m hm => ⟨Q m, hq m hm, rfl⟩) (fun x => ?_)
  simpa only [lift_form, Algebra.smul_def] using (he (X.lift x)).symm.trans (h x)

variable {Y : PV}

local notation "mkIdx" => toLex (α := X.ι × Y.ι)


/-- Pair of infinitesimal points on the Segre product. -/
def pair (q : Y.Inf R) : (X.prod Y).Inf R where
  base := (p.base, q.base)
  coord i := p.coord (ofLex (α := X.ι × Y.ι) i).1 * q.coord (ofLex (α := X.ι × Y.ι) i).2
  reduce i := by rw [map_mul, reduce, reduce]
  norm := by
    rw [X.prod_lead]
    change p.coord (X.lead p.base) * q.coord (Y.lead q.base) = 1
    simp
  vanish := by
    intro d P hp h
    refine p.transfer _ _ hp (fun x => ?_)
    simp_rw [mul_comm (algebraMap ℂ R _)]
    refine q.transfer _ _ hp (fun y => ?_)
    simp_rw [mul_comm _ (algebraMap ℂ R (X.coord _ _)), ← map_mul]
    change aeval (fun i => Algebra.ofId ℂ R ((X.prod Y).coord (x,y) i)) P = 0
    rw [← comp_aeval_apply]
    have hh : aeval ((X.prod Y).coord (x,y)) P = 0 := by simpa using h (x,y)
    rw [hh, map_zero]

@[simp] lemma pair_base (q : Y.Inf R) :
    (p.pair q).base = (p.base,q.base) := rfl

lemma pair_coord (q : Y.Inf R) (i : X.ι) (j : Y.ι) :
    (p.pair q).coord (mkIdx (i,j)) = p.coord i * q.coord j := rfl

@[simp] lemma pair_map (q : Y.Inf R) (f : R →ₐ[ℂ] S) :
    (p.pair q).map f = (p.map f).pair (q.map f) :=
  ext fun _ => _root_.map_mul f _ _

@[simp] lemma pair_lift (x : X) (y : Y) :
    (X.lift x : X.Inf R).pair (Y.lift y) = (X.prod Y).lift (x,y) :=
  ext fun _ => (_root_.map_mul (algebraMap ℂ R) _ _).symm

lemma prod_coord_mul (q : (X.prod Y).Inf R) (i i' : X.ι) (j j' : Y.ι) :
    q.coord (mkIdx (i,j)) * q.coord (mkIdx (i',j')) =
      q.coord (mkIdx (i,j')) * q.coord (mkIdx (i',j)) := by
  have hp (i : X.ι) (j : Y.ι) : (MvPolynomial.X (mkIdx (i,j)) :
      MvPolynomial (X.prod Y).ι ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ _
  have e := q.aeval_coord_eq ((hp i j).mul (hp i' j')) ((hp i j').mul (hp i' j)) (by
    funext z
    change aeval ((X.prod Y).coord z) _ = aeval ((X.prod Y).coord z) _
    simp only [map_mul, aeval_X]
    change X.coord z.1 i * Y.coord z.2 j * (X.coord z.1 i' * Y.coord z.2 j') =
      X.coord z.1 i * Y.coord z.2 j' * (X.coord z.1 i' * Y.coord z.2 j)
    ac_rfl)
  simpa only [map_mul, aeval_X] using e

end SAV.PV.Inf
