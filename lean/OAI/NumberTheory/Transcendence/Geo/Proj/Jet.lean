module

public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
public import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial

/-!
# Jet interpolation

A morphism to projective space separates jets if it's a monomorphism.
More precisely over a field, one may prescribe jets of total order ≤ n+1
at distinct rational points and interpolate by a homogeneous polynomial of
degree n (order k here means modulo maximal ideal to power k).

For a single point we also have a relative lemma over a local ring,
at a section point.
-/

public section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.PSpace

variable {T : Scheme.{0}} {ι : Type}

/-- Equality of points detected by projections of a monic lift. -/
private theorem pt_ext {S U : Scheme.{0}} {f : T ⟶ S} {g : T ⟶ U}
    [Mono (prod.lift f g)] {A : Type} [CommRing A] {x y : T.pt A}
    (h : f.pt x = f.pt y) (k : g.pt x = g.pt y) : x = y := by
  apply Scheme.pt.ext
  rw [← cancel_mono (prod.lift f g), prod.comp_lift, prod.comp_lift]
  exact congrArg₂ prod.lift (congrArg Scheme.pt.hom h) (congrArg Scheme.pt.hom k)

open MvPolynomial

section Local

variable {R : Type} [CommRing R] [IsLocalRing R]
  (f : T ⟶ Sp R) {g : T ⟶ PSpace ι} [Mono (prod.lift f g)] {s : ι → T.Raw}
  {x : T.pt R}

/-- Linear forms through the point generate its ideal in the stalk. -/
theorem HasCoords.ker_evalOs (h : HasCoords g s) (hx : f.pt x = Sp.pt (.id R)) :
    RingHom.ker x.evalOs =
      Ideal.span (Set.range fun ij : ι × ι =>
        (s ij.1 * f.spCoord (x.eval (s ij.2)) - s ij.2 * f.spCoord (x.eval (s ij.1))) x.support) := by
  let L := fun ij : ι × ι =>
    (s ij.1 * f.spCoord (x.eval (s ij.2)) - s ij.2 * f.spCoord (x.eval (s ij.1))) x.support
  let I := Ideal.span (Set.range L)
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · let q := Ideal.Quotient.mk I
    let a := (f.pt (T.ptOs x.support)).toRingHom
    have e : q = (q.comp a).comp x.evalOs := by
      apply Scheme.ptOs_map_injective
      rw [← Scheme.pt.map_map, x.ptOs_map_evalOs]
      apply pt_ext (f := f) (g := g)
      · rw [Scheme.pt.pt_map, Scheme.pt.pt_map, hx, Sp.pt_map, RingHom.comp_id]
        simpa only [a, Sp.pt_toRingHom] using Sp.pt_map a q
      · rw [Scheme.pt.pt_map, Scheme.pt.pt_map]
        apply (((h.rep_ptOs _).map q).eq_iff_cross ((h.rep x).map (q.comp a))).mpr
        intro i j
        have hz : q (L (i, j)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))
        simp only [L, Pi.sub_apply, Pi.mul_apply, Scheme.Hom.spCoord_apply,
          map_sub, map_mul, sub_eq_zero] at hz
        exact hz
    intro v hv
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q v = 0
    rw [e, RingHom.comp_apply, RingHom.mem_ker.mp hv, map_zero]
  · rintro _ ⟨⟨i,j⟩, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [← x.eval_def]
    simp [hx, mul_comm]

theorem HasCoords.jet_local (h : HasCoords g s) (hx : f.pt x = Sp.pt (.id R))
    (n : ℕ) (v : T.Os x.support) :
    ∃ p, p.IsHomogeneous n ∧
      v - f.polyRaw s p x.support ∈ RingHom.ker x.evalOs ^ (n+1) := by
  induction n generalizing v with
  | zero =>
    exact ⟨C (x.evalOs v), isHomogeneous_C _ _, by
      rw [pow_one, RingHom.mem_ker, map_sub, ← x.eval_def]; simp [hx]⟩
  | succ n ih =>
    let J := RingHom.ker x.evalOs
    let F := (Pi.evalRingHom _ x.support).comp (f.polyRaw s)
    let Good := fun a => ∃ p : MvPolynomial ι R, p.IsHomogeneous (n+1) ∧
      a - F p ∈ J ^ (n+1+1)
    have add {a b} : Good a → Good b → Good (a+b) := by
      rintro ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
      refine ⟨p+q, hp.add hq, ?_⟩
      rw [map_add, add_sub_add_comm]
      exact add_mem ha hb
    have core (b : T.Os x.support) (hb : b ∈ J) : ∀ a, Good (a*b) := by
      rw [show J = _ from h.ker_evalOs f hx] at hb
      induction hb using Submodule.span_induction with
      | zero =>
        intro a
        exact ⟨0, isHomogeneous_zero .., by simp⟩
      | add _ _ _ _ ha hb => intro c; rw [mul_add]; exact add (ha c) (hb c)
      | smul _ _ _ h => intro a; rw [smul_eq_mul, ← mul_assoc]; apply h
      | mem b hb =>
        have hbj : b ∈ J := by
          rw [show J = _ from h.ker_evalOs f hx]
          exact Ideal.subset_span hb
        obtain ⟨⟨i,j⟩, hb⟩ := hb
        let l := MvPolynomial.X i * C (x.eval (s j)) - MvPolynomial.X j * C (x.eval (s i))
        have hl : l.IsHomogeneous 1 :=
          ((isHomogeneous_X ..).mul (isHomogeneous_C ..)).sub
            ((isHomogeneous_X ..).mul (isHomogeneous_C ..))
        have e : F l = b := by
          change f.polyRaw s l x.support = b
          simpa only [l, map_sub, map_mul, Scheme.Hom.polyRaw_C, Scheme.Hom.polyRaw_X] using hb
        intro a
        obtain ⟨p, hp, ha⟩ := ih a
        refine ⟨p*l, hp.mul hl, ?_⟩
        rw [map_mul, e, ← sub_mul, pow_succ]
        exact Ideal.mul_mem_mul ha hbj
    obtain ⟨i, hi⟩ := (h.unimod x).exists_isUnit
    obtain ⟨a, ha⟩ := (show _ ∣ x.evalOs v from (hi.pow (n+1)).dvd)
    let q := MvPolynomial.X i ^ (n+1) * C a
    have hb : v - F q ∈ J := by
      change v - f.polyRaw s q x.support ∈ RingHom.ker x.evalOs
      rw [RingHom.mem_ker, map_sub, ← x.eval_def]
      simp [q, hx, ha]
    change Good v
    rw [← sub_add_cancel v (F q)]
    refine add (by simpa using core _ hb 1) ?_
    exact ⟨q, (isHomogeneous_X_pow ..).mul (isHomogeneous_C ..), by simp⟩

end Local

section Field

open IsLocalRing

variable {K : Type} [Field K] (f : T ⟶ Sp K) {g : T ⟶ PSpace ι}
  [Mono (prod.lift f g)] {s : ι → T.Raw} {x y : T.pt K}

theorem HasCoords.jet (h : HasCoords g s) (hx : f.pt x = Sp.pt (.id K))
    (n : ℕ) (v : T.Os x.support) :
    ∃ p, p.IsHomogeneous n ∧
      v - f.polyRaw s p x.support ∈ maximalIdeal _ ^ (n+1) := by
  obtain ⟨p, hp, e⟩ := h.jet_local f hx n v
  refine ⟨p, hp, Ideal.pow_right_mono ?_ _ e⟩
  exact fun _ hv hu => (hu.map x.evalOs).ne_zero (RingHom.mem_ker.mp hv)

theorem HasCoords.separate (h : HasCoords g s) (hx : f.pt x = Sp.pt (.id K))
    (hy : f.pt y = Sp.pt (.id K)) (hne : x ≠ y) :
    ∃ l, l.IsHomogeneous 1 ∧ IsUnit (f.polyRaw s l x.support) ∧
      f.polyRaw s l y.support ∈ maximalIdeal _ := by
  have : g.pt x ≠ g.pt y := fun he => hne (pt_ext (hx.trans hy.symm) he)
  rw [Ne, (h.rep x).eq_iff_cross (h.rep y)] at this
  push Not at this
  obtain ⟨i, j, he⟩ := this
  refine ⟨MvPolynomial.X i * C (y.eval (s j)) - MvPolynomial.X j * C (y.eval (s i)),
    ((isHomogeneous_X ..).mul (isHomogeneous_C ..)).sub
      ((isHomogeneous_X ..).mul (isHomogeneous_C ..)), ?_, ?_⟩
  · rw [← isUnit_map_iff x.evalOs, ← x.eval_def, isUnit_iff_ne_zero]
    simp [hx, sub_ne_zero, he]
  · rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff y.evalOs, ← y.eval_def]
    simp [hy, mul_comm]

variable {κ : Type*} [Fintype κ]

theorem HasCoords.jets (h : HasCoords g s) {x : κ → T.pt K}
    (hx : ∀ i, f.pt (x i) = Sp.pt (.id K)) (hinj : Function.Injective x)
    {m : κ → ℕ} {n : ℕ} (hn : ∑ i, m i ≤ n+1)
    (v : ∀ i, T.Os (x i).support) :
    ∃ p, p.IsHomogeneous n ∧
      ∀ i, v i - f.polyRaw s p (x i).support ∈ maximalIdeal _ ^ m i := by
  classical
  let F (i : κ) := (Pi.evalRingHom _ (x i).support).comp (f.polyRaw s)
  let J (i : κ) := maximalIdeal (T.Os (x i).support) ^ m i
  have (i : κ) : ∃ p, p.IsHomogeneous n ∧ v i - F i p ∈ J i ∧
      ∀ j, j ≠ i → F j p ∈ J j := by
    by_cases hi : m i = 0
    · exact ⟨0, isHomogeneous_zero .., by simp [J, hi], fun j _ => by simp⟩
    let S := Finset.univ.erase i
    let r := ∑ j ∈ S, m j
    have e : m i + r ≤ n+1 :=
      (Finset.add_sum_erase _ m (Finset.mem_univ i)).trans_le hn
    choose! l hl hu hz using fun j (hj : j ∈ S) =>
      h.separate f (hx i) (hx j) (hinj.ne (Finset.mem_erase.mp hj).1.symm)
    let b := ∏ j ∈ S, l j ^ m j
    have hb : b.IsHomogeneous r := IsHomogeneous.prod _ _ _ fun j hj => by
      simpa using (hl j hj).pow (m j)
    have : IsUnit (F i b) := by
      simp only [b, map_prod, map_pow]
      exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
        (fun j hj => (hu j hj).pow _)
    obtain ⟨a, ha⟩ : F i b ∣ v i := this.dvd
    obtain ⟨p, hp, hv⟩ := h.jet f (hx i) (n-r) a
    refine ⟨b*p, ?_, ?_, fun j hj => ?_⟩
    · simpa only [Nat.add_sub_of_le (show r ≤ n by omega)] using hb.mul hp
    · rw [ha, map_mul, ← mul_sub]
      apply Ideal.mul_mem_left
      exact Ideal.pow_le_pow_right (show m i ≤ (n-r)+1 by omega) hv
    · have hj : j ∈ S := by simp [S, hj]
      rw [map_mul]
      apply Ideal.mul_mem_right
      simp only [b, map_prod, map_pow]
      rw [← Finset.mul_prod_erase _ _ hj]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hz j hj) _)
  choose p hp hv hz using this
  refine ⟨∑ i, p i, IsHomogeneous.sum _ _ _ fun i _ => hp i, fun i => ?_⟩
  change v i - F i (∑ j, p j) ∈ J i
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sub_sub]
  exact sub_mem (hv i) (Ideal.sum_mem _ fun j hj => hz j i (Finset.mem_erase.mp hj).1.symm)

end Field


end AlgebraicGeometry.PSpace

namespace MvPolynomial

variable {ι R : Type*} [CommSemiring R]

theorem homogeneousSubmodule_eq_span_prod (n : ℕ) :
    homogeneousSubmodule ι R n =
      Submodule.span R (Set.range fun j : Fin n → ι => ∏ i, X (j i)) := by
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X, Submodule.span_pow]
  congr 1
  ext p
  simp only [Set.mem_pow, List.prod_ofFn]
  constructor
  · rintro ⟨f, rfl⟩
    choose j hj using fun i => show ∃ x, X x = (f i).val from (f i).property
    exact ⟨j, Finset.prod_congr rfl fun i _ => hj i⟩
  · rintro ⟨j, rfl⟩
    exact ⟨fun i => ⟨_, Set.mem_range_self (j i)⟩, rfl⟩

theorem IsHomogeneous.exists_sum_prod_X [Fintype ι] {n : ℕ}
    {p : MvPolynomial ι R} (h : p.IsHomogeneous n) :
    ∃ c : (Fin n → ι) → R, ∑ j, C (c j) * ∏ i, X (j i) = p := by
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_eq_span_prod,
    Submodule.mem_span_range_iff_exists_fun] at h
  simpa only [smul_eq_C_mul] using h

end MvPolynomial

namespace AlgebraicGeometry.PSpace

variable {T : Scheme.{0}} {ι K : Type} [Fintype ι] [Field K]
  (f : T ⟶ Sp K) {g : T ⟶ PSpace ι} [Mono (prod.lift f g)] {s : ι → T.Raw}

theorem HasCoords.jet_sum (h : HasCoords g s) {x : T.pt K}
    (hx : f.pt x = Sp.pt (.id K)) (n : ℕ) (v : T.Os x.support) :
    ∃ c : (Fin n → ι) → K,
      v - (∑ j, f.spCoord (c j) * ∏ i, s (j i)) x.support ∈
        IsLocalRing.maximalIdeal _ ^ (n+1) := by
  obtain ⟨p, hp, hv⟩ := h.jet f hx n v
  obtain ⟨c, rfl⟩ := hp.exists_sum_prod_X
  exact ⟨c, by simpa using hv⟩

theorem HasCoords.jets_sum (h : HasCoords g s)
    {κ : Type*} [Fintype κ] {x : κ → T.pt K}
    (hx : ∀ i, f.pt (x i) = Sp.pt (.id K)) (hinj : Function.Injective x)
    {m : κ → ℕ} {n : ℕ} (hn : ∑ i, m i ≤ n+1)
    (v : ∀ i, T.Os (x i).support) :
    ∃ c : (Fin n → ι) → K,
      ∀ i, v i - (∑ j, f.spCoord (c j) * ∏ a, s (j a)) (x i).support ∈
        IsLocalRing.maximalIdeal _ ^ m i := by
  obtain ⟨p, hp, hv⟩ := h.jets f hx hinj hn v
  obtain ⟨c, rfl⟩ := hp.exists_sum_prod_X
  exact ⟨c, by simpa using hv⟩

end AlgebraicGeometry.PSpace
