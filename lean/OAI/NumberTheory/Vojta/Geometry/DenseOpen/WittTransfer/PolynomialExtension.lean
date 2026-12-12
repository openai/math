module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.FrobeniusExtraction

/-!
# Extending Frobenius probes to polynomial rings

The main construction `Probes.poly` takes a separating family of forms on
coefficients in an ultraproduct and constructs one on polynomials, with degree
control after extraction. Polynomial variables act by q-th powers; we sort
monomials by residues modulo q.

All rings here will ultimately be domains, and q will be a power of the
characteristic (at each index) although that's not required yet.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth

open Filter MvPolynomial


/-- Convenient wrapper to use with sequences representing a given class. -/
def Rep {I : Type} {u : Ultrafilter I} {S : I → Type} [∀ i, CommRing (S i)]
    (x : Ultrafield u S) (xs : ∀ i, S i) : Prop := Ultrafield.mk xs = x

namespace Rep
variable {I : Type} {u : Ultrafilter I} {S : I → Type} [∀ i, CommRing (S i)]
  {x y : Ultrafield u S} {xs ys : ∀ i, S i}

theorem rep (x : Ultrafield u S) : Rep x x.rep := Ultrafield.mk_rep x

theorem mk (xs : ∀ i, S i) : Rep (Ultrafield.mk (u := u) xs) xs := rfl

theorem congr (h : Rep x xs) (he : ∀ᶠ i in u, xs i = ys i) : Rep x ys :=
  (Ultrafield.mk_eq_mk.mpr he).symm.trans h

theorem eq_iff (h : Rep x xs) (h' : Rep y ys) :
    x = y ↔ ∀ᶠ i in u, xs i = ys i := by
  rw [← Ultrafield.mk_eq_mk, h, h']

theorem ne_iff (h : Rep x xs) (h' : Rep y ys) :
    x ≠ y ↔ ∀ᶠ i in u, xs i ≠ ys i := by
  rw [← Ultrafield.mk_ne_mk, h, h']

theorem eq (h : Rep x xs) (h' : Rep x ys) : ∀ᶠ i in u, xs i = ys i :=
  (h.eq_iff h').mp rfl

theorem zero : Rep (0 : Ultrafield u S) (fun _ => 0) := map_zero Ultrafield.mk

theorem one : Rep (1 : Ultrafield u S) (fun _ => 1) := map_one Ultrafield.mk

theorem add (h : Rep x xs) (h' : Rep y ys) : Rep (x+y) (fun i => xs i + ys i) :=
  (map_add Ultrafield.mk xs ys).trans (congrArg₂ _ h h')

theorem mul (h : Rep x xs) (h' : Rep y ys) : Rep (x*y) (fun i => xs i * ys i) :=
  (map_mul Ultrafield.mk xs ys).trans (congrArg₂ _ h h')

theorem neg (h : Rep x xs) : Rep (-x) (fun i => -xs i) :=
  (map_neg Ultrafield.mk xs).trans (congrArg _ h)

theorem pow (h : Rep x xs) (n : ℕ) : Rep (x ^ n) (fun i => xs i ^ n) :=
  (map_pow Ultrafield.mk xs n).trans (congrArg (· ^ n) h)

theorem sum {J : Type} {x : J → Ultrafield u S} {xs : J → ∀ i, S i}
    (s : Finset J) (h : ∀ j ∈ s, Rep (x j) (xs j)) :
    Rep (∑ j ∈ s, x j) (fun i => ∑ j ∈ s, xs j i) := by
  unfold Rep
  rw [show (fun i => ∑ j ∈ s, xs j i) = (∑ j ∈ s, xs j) by ext i; simp, map_sum]
  exact Finset.sum_congr rfl h

theorem map {T : I → Type} [∀ i, CommRing (T i)] (h : Rep x xs)
    (f : ∀ i, S i →+* T i) : Rep (Ultrafield.map f x) (fun i => f i (xs i)) := by
  unfold Rep at *
  rw [← Ultrafield.map_mk, h]

end Rep

/-- A separating family of linear forms. -/
structure Probes {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) where
  maps : Set (S →+ R)
  linear : ∀ φ ∈ maps, ∀ a x, φ (e a * x) = a * φ x
  sep {x} : x ≠ 0 → ∃ φ ∈ maps, φ x ≠ 0

variable {I : Type} {u : Ultrafilter I} {S : I → Type} [∀ i, CommRing (S i)]
variable {σ : Type}

/-- Internal polynomials. -/
abbrev InternalPolynomial (σ : Type) (u : Ultrafilter I) (S : I → Type) [∀ i, CommRing (S i)] :=
  Ultrafield u (fun i => MvPolynomial σ (S i))

/-- Scaled degree bound. -/
def DegLe (q : I → ℕ) (x : InternalPolynomial σ u S) (n : ℕ) : Prop :=
  ∀ᶠ i in u, totalDegree (x.rep i) ≤ n * q i

variable {q : I → ℕ}

theorem Rep.degLe {x : InternalPolynomial σ u S} {xs : ∀ i, MvPolynomial σ (S i)}
    (h : Rep x xs) {n : ℕ} :
    DegLe q x n ↔ ∀ᶠ i in u, totalDegree (xs i) ≤ n * q i := by
  apply eventually_congr
  filter_upwards [h.eq (Rep.rep _)] with i hi
  rw [hi]

namespace DegLe
variable {x y : InternalPolynomial σ u S} {n m : ℕ}

theorem mono (hx : DegLe q x n) (h : n ≤ m) : DegLe q x m := by
  filter_upwards [hx] with i hi using hi.trans (Nat.mul_le_mul_right _ h)

theorem zero : DegLe q (0 : InternalPolynomial σ u S) n :=
  Rep.zero.degLe.mpr (.of_forall fun _ => by simp)

theorem one : DegLe q (1 : InternalPolynomial σ u S) n :=
  Rep.one.degLe.mpr (.of_forall fun _ => by simp)

theorem add (hx : DegLe q x n) (hy : DegLe q y n) : DegLe q (x+y) n := by
  apply ((Rep.rep x).add (Rep.rep y)).degLe.mpr
  filter_upwards [hx, hy] with i hi hj
  exact (totalDegree_add _ _).trans (max_le hi hj)

theorem neg (hx : DegLe q x n) : DegLe q (-x) n := by
  apply (Rep.rep x).neg.degLe.mpr
  filter_upwards [hx] with i hi using by simpa

theorem mul (hx : DegLe q x n) (hy : DegLe q y m) : DegLe q (x*y) (n+m) := by
  apply ((Rep.rep x).mul (Rep.rep y)).degLe.mpr
  filter_upwards [hx, hy] with i hi hj
  rw [add_mul]
  exact (totalDegree_mul _ _).trans (add_le_add hi hj)

theorem sum {J : Type} {x : J → InternalPolynomial σ u S} (s : Finset J)
    (h : ∀ j ∈ s, DegLe q (x j) n) : DegLe q (∑ j ∈ s, x j) n :=
  Finset.sum_induction x (DegLe q · n) (fun _ _ => add) zero h

end DegLe

/-- Controlled-degree internal polynomials. -/
def bd (σ : Type) (u : Ultrafilter I) (S : I → Type) [∀ i, CommRing (S i)]
    (q : I → ℕ) : Subring (InternalPolynomial σ u S) where
  carrier := {x | ∃ n, DegLe q x n}
  zero_mem' := ⟨0, .zero⟩
  one_mem' := ⟨0, .one⟩
  add_mem' := by
    rintro _ _ ⟨n, hx⟩ ⟨m, hy⟩
    exact ⟨max n m, (hx.mono (le_max_left ..)).add (hy.mono (le_max_right ..))⟩
  neg_mem' := by rintro _ ⟨n, hx⟩; exact ⟨n, hx.neg⟩
  mul_mem' := by rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩; exact ⟨_, hx.mul hy⟩

variable {R : Type} [CommRing R]

/-- Action by standard polynomials, variables acting by q-powers. -/
def polyMap (σ : Type) (e : R →+* Ultrafield u S) (q : I → ℕ) :
    MvPolynomial σ R →+* bd σ u S q :=
  eval₂Hom
    (((Ultrafield.map (fun _ => C)).comp e).codRestrict _ fun a =>
      ⟨0, ((Rep.rep (e a)).map (fun _ => C)).degLe.mpr (.of_forall fun i => by simp)⟩)
    (fun s => ⟨Ultrafield.mk (fun i => X s ^ q i), 1,
      (Rep.mk _).degLe.mpr (.of_forall fun i => by
        cases subsingleton_or_nontrivial (S i)
        · rw [Subsingleton.elim (X s ^ q i) 0]; simp
        · simp [totalDegree_X_pow])⟩)

theorem Rep.polyMap_C (σ : Type) {e : R →+* Ultrafield u S}
    {a : R} {as : ∀ i, S i} (h : Rep (e a) as) :
    Rep (polyMap σ e q (C a)).val (fun i => C (as i)) := by
  simp only [polyMap, eval₂Hom_C]
  exact h.map _

theorem rep_polyMap_X (e : R →+* Ultrafield u S) (q : I → ℕ) (s : σ) :
    Rep (polyMap σ e q (X s)).val (fun i => X s ^ q i) := by
  simp only [polyMap, eval₂Hom_X']
  rfl

/-- Internal coefficient map at an internal multiindex. -/
def ic (d : I → σ →₀ ℕ) (x : InternalPolynomial σ u S) : Ultrafield u S :=
  Ultrafield.mk fun i => AddMonoidAlgebra.coeff (x.rep i) (d i)

theorem Rep.ic {x : InternalPolynomial σ u S} {xs : ∀ i, MvPolynomial σ (S i)} (h : Rep x xs)
    (d : I → σ →₀ ℕ) :
    Rep (ic d x) (fun i => AddMonoidAlgebra.coeff (xs i) (d i)) := by
  refine (Rep.mk _).congr ?_
  filter_upwards [h.eq (Rep.rep _)] with i hi
  rw [hi]

theorem ic_zero (d : I → σ →₀ ℕ) : ic d (0 : InternalPolynomial σ u S) = 0 := by
  rw [(Rep.zero.ic d).eq_iff Rep.zero]
  simp

theorem ic_add (d : I → σ →₀ ℕ) (x y : InternalPolynomial σ u S) :
    ic d (x+y) = ic d x + ic d y := by
  have hx := Rep.rep x
  have hy := Rep.rep y
  rw [((hx.add hy).ic d).eq_iff ((hx.ic d).add (hy.ic d))]
  simp

/-- Degree inequality when extracting exponents modulo q. -/
theorem deg_le_shift {q n : ℕ} (hq : 0 < q) {d b : σ →₀ ℕ}
    (h : Finsupp.degree (q • d + b) ≤ n * q) : Finsupp.degree d ≤ n := by
  rw [map_add, map_nsmul, smul_eq_mul, mul_comm n] at h
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right ..).trans h) hq

theorem DegLe.degree_of_ic (hq : ∀ i, 0 < q i) {x : InternalPolynomial σ u S} {n : ℕ}
    (hx : DegLe q x n) {d : σ →₀ ℕ} {b : I → σ →₀ ℕ}
    (hne : ic (fun i => q i • d + b i) x ≠ 0) :
    Finsupp.degree d ≤ n := by
  unfold DegLe at hx
  unfold ic at hne
  obtain ⟨i, hdeg, hm⟩ := (hx.and (Ultrafield.mk_ne_zero.mp hne)).exists
  exact deg_le_shift (hq i) ((le_totalDegree (mem_support_iff.mpr hm)).trans hdeg)

theorem exists_probe_poly [Finite σ] (hq : ∀ i, 0 < q i)
    (φ : Ultrafield u S →+ R) (b : I → σ →₀ ℕ) :
    ∃ ψ : bd σ u S q →+ MvPolynomial σ R, ∀ x d,
      AddMonoidAlgebra.coeff (ψ x) d = φ (ic (fun i => q i • d + b i) x.val) := by
  let c (x : bd σ u S q) (d : σ →₀ ℕ) :=
    φ (ic (fun i => q i • d + b i) x.val)
  have hfin (x) : (Function.support (c x)).Finite := by
    obtain ⟨n, hx⟩ := x.property
    refine (Finsupp.finite_of_degree_le n).subset fun d hd => ?_
    refine hx.degree_of_ic hq (b := b) ?_
    exact fun h => hd (by simp [c, h])
  let p (x : bd σ u S q) : MvPolynomial σ R :=
    AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (c x) (hfin x))
  have hp (x d) : AddMonoidAlgebra.coeff (p x) d = φ (ic (fun i => q i • d + b i) x.val) := rfl
  refine ⟨{ toFun := p, map_zero' := ?_, map_add' := ?_ }, hp⟩
  · ext d; simp [hp, ic_zero]
  · intro x y; ext d; simp [hp, ic_add]

theorem probe_poly_X (e : R →+* Ultrafield u S)
    {φ : Ultrafield u S →+ R} {ψ : bd σ u S q →+ MvPolynomial σ R}
    {b : I → σ →₀ ℕ} (hb : ∀ᶠ i in u, ∀ s, b i s < q i)
    (hc : ∀ x d, AddMonoidAlgebra.coeff (ψ x) d = φ (ic (fun i => q i • d + b i) x.val))
    (s : σ) (x : bd σ u S q) :
    ψ (polyMap σ e q (X s) * x) = X s * ψ x := by
  classical
  have hx := Rep.rep x.val
  have h : Rep (polyMap σ e q (X s) * x).val (fun i => X s ^ q i * x.val.rep i) :=
    (rep_polyMap_X e q s).mul hx
  ext d
  rw [hc]
  by_cases hd : Finsupp.single s 1 ≤ d
  · obtain ⟨d, rfl⟩ := exists_add_of_le hd
    rw [coeff_X_mul, hc]
    congr 1
    rw [(h.ic _).eq_iff (hx.ic _)]
    apply Eventually.of_forall
    intro i
    rw [smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, add_assoc,
      X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  · rw [Finsupp.single_le_iff] at hd
    have hd0 : d s = 0 := by omega
    rw [coeff_X_mul', ite_eq_right (by simp [hd0])]
    suffices ic (fun i => q i • d + b i) (polyMap σ e q (X s) * x).val = 0 by
      rw [this, map_zero]
    rw [(h.ic _).eq_iff Rep.zero]
    filter_upwards [hb] with i hi
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_right]
    rw [Finsupp.single_le_iff]
    simpa [hd0] using hi s

theorem nonzero_ic [Finite σ] (hq : ∀ i, 0 < q i)
    {x : bd σ u S q} (hx : x ≠ 0) :
    ∃ (d : σ →₀ ℕ) (b : I → σ →₀ ℕ), (∀ᶠ i in u, ∀ s, b i s < q i) ∧
      ic (fun i => q i • d + b i) x.val ≠ 0 := by
  obtain ⟨n, hxdeg⟩ := x.property
  have hx' : ∀ᶠ i in u, x.val.rep i ≠ 0 :=
    ((Rep.rep _).ne_iff Rep.zero).mp (fun h => hx (Subtype.ext h))
  let D := {d : σ →₀ ℕ | Finsupp.degree d ≤ n}
  have : Finite D := Finsupp.finite_of_degree_le n
  have h : ∀ᶠ i in u, ∃ d : D, ∃ b : σ →₀ ℕ, (∀ s, b s < q i) ∧
      AddMonoidAlgebra.coeff (x.val.rep i) (q i • d.val + b) ≠ 0 := by
    filter_upwards [hx', hxdeg] with i hi hi'
    obtain ⟨e, he⟩ : ∃ e, AddMonoidAlgebra.coeff (x.val.rep i) e ≠ 0 := by
      contrapose! hi
      ext; simp [hi]
    let d := Finsupp.equivFunOnFinite.symm (fun s => e s / q i)
    let b := Finsupp.equivFunOnFinite.symm (fun s => e s % q i)
    have hdb : q i • d + b = e := by ext; simp [d, b, Nat.div_add_mod]
    rw [← hdb] at he
    exact ⟨⟨d, deg_le_shift (hq i) ((le_totalDegree (mem_support_iff.mpr he)).trans hi')⟩,
      b, fun s => Nat.mod_lt _ (hq i), he⟩
  obtain ⟨d, hd⟩ := frequently_exists.mp h.frequently
  obtain ⟨b, hb⟩ := (Ultrafilter.frequently_iff_eventually.mp hd).choice
  obtain ⟨hb, hb'⟩ := eventually_and.mp hb
  exact ⟨d, b, hb, Ultrafield.mk_ne_zero.mpr hb'⟩

variable {e : R →+* Ultrafield u S}

/-- Extended probes. -/
def Probes.poly (P : Probes e) (σ : Type) [Finite σ] (hq : ∀ i, 0 < q i) :
    Probes (polyMap σ e q) where
  maps := {ψ | ∃ φ ∈ P.maps, ∃ b : I → σ →₀ ℕ, (∀ᶠ i in u, ∀ s, b i s < q i) ∧
    ∀ x d, AddMonoidAlgebra.coeff (ψ x) d = φ (ic (fun i => q i • d + b i) x.val)}
  linear := by
    rintro ψ ⟨φ, hφ, b, hb, hc⟩ a
    induction a using MvPolynomial.induction_on with
    | C a =>
      intro x
      ext d
      rw [coeff_C_mul, hc, hc, ← P.linear φ hφ]
      congr 1
      have hx := Rep.rep x.val
      have ha := Rep.rep (e a)
      simp only [Subring.coe_mul]
      rw [((ha.polyMap_C σ).mul hx |>.ic _).eq_iff (ha.mul (hx.ic _))]
      simp
    | add _ _ ih ih' =>
      intro x
      rw [map_add, add_mul, map_add, ih, ih', add_mul]
    | mul_X a s ih =>
      intro x
      rw [map_mul (polyMap σ e q), mul_assoc, ih, probe_poly_X e hb hc, mul_assoc]
  sep := by
    intro x hx
    obtain ⟨d, b, hb, h⟩ := nonzero_ic hq hx
    obtain ⟨φ, hφ, h⟩ := P.sep h
    obtain ⟨ψ, hc⟩ := exists_probe_poly hq φ b
    refine ⟨ψ, ⟨φ, hφ, b, hb, hc⟩, fun he => h ?_⟩
    rw [← hc, he, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

theorem Probes.poly_deg [Finite σ] {P : Probes e} {hq : ∀ i, 0 < q i}
    {ψ} (hψ : ψ ∈ (P.poly σ hq).maps)
    {x : bd σ u S q} {n : ℕ} (hx : DegLe q x.val n) :
    totalDegree (ψ x) ≤ n := by
  obtain ⟨φ, _, b, _, hc⟩ := hψ
  refine Finset.sup_le fun d hd => hx.degree_of_ic hq (b := b) (fun he => ?_)
  exact mem_support_iff.mp hd (by rw [hc, he, map_zero])

theorem Probes.poly_coeff [Finite σ] {P : Probes e} {hq : ∀ i, 0 < q i}
    {ψ} (hψ : ψ ∈ (P.poly σ hq).maps)
    (x : bd σ u S q) (d : σ →₀ ℕ) :
    ∃ φ ∈ P.maps, ∃ c, AddMonoidAlgebra.coeff (ψ x) d = φ (ic c x.val) := by
  obtain ⟨φ, hφ, _, _, hc⟩ := hψ
  exact ⟨φ, hφ, _, hc x d⟩

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
