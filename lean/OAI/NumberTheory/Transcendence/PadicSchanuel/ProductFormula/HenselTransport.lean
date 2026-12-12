module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.ConcentrationSpec
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import OAI.NumberTheory.Transcendence.Shared.TateLocal
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.ValuativePairs
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Hensel transport along a p-adic line segment

When an algebraically independent tuple moves a short distance, a common field
automorphism can transport algebraic coordinates over the tuple by a controlled
distance while preserving a marker. The bound uses the derivatives of equations
for the algebraic coordinates.

Hensel iteration in a Tate algebra lifts the coordinates along the joining line
segment. The endpoints are algebraically independent, so specializing at either
endpoint gives the same algebraic relations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

open Polynomial

namespace Transport

variable {ι : Type}

-- Build stronger divisibility for Newton correction
lemma correct {R : Type} [NormedCommRing R] [CompleteSpace R]
    (h : ∀ x : R, ‖x‖ ≤ 1)
    (q : R[X]) (x e : R) (he : ‖e‖ < 1)
    (hd : e * ((derivative q).eval x)^2 ∣ q.eval x) :
    ∃ y, q.eval y = 0 ∧ e ∣ y - x := by
  obtain ⟨b,hb⟩ := hd
  rw [mul_right_comm] at hb
  have small : ‖e*b‖ < 1 := (norm_mul_le ..).trans_lt <|
    (mul_le_of_le_one_right (norm_nonneg _) (h b)).trans_lt he
  have fixed (g : R[X]) : ∃ t, t = -1 + (e*b) * g.eval t := by
    let F t := -1 + (e*b) * g.eval t
    have c : ContractingWith ‖e*b‖₊ F := by
      refine ⟨small, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
      obtain ⟨z,hz⟩ := g.sub_dvd_eval_sub u v
      unfold F
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, hz]
      exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (h z))) (norm_nonneg _))
    obtain ⟨t,ht,_⟩ := c.exists_fixedPoint 0 (edist_ne_top _ _)
    exact ⟨t,ht.symm⟩
  obtain ⟨y,hy,hy'⟩ := PeriodRelations.FinitePlaces.PolynomialModel.contracts.correct q x _ hb fixed
  exact ⟨y,hy,dvd_trans (dvd_mul_right ..) hy'⟩

-- Ring-hom polynomial specialization
def poly {R : Type} [CommRing R] (A : ι → R) : MvPolynomial ι ℤ →+* R :=
  (MvPolynomial.aeval A).toRingHom

lemma comp_poly {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {A : ι → R} {B : ι → S} (h : ∀ i, f (A i) = B i) :
    f.comp (poly A) = poly B := by
  ext <;> simp [poly,h]

/-- Given a root, perturb base coordinates by multiples of d²e,
d the initial derivative and e a small element. The derivative
at the old root, after base perturbation, thus agrees with d up to a unit
factor. Newton gives a corresponding new root congruent modulo e. -/
lemma deform {R : Type} [NormedCommRing R] [CompleteSpace R]
    (h : ∀ x : R, ‖x‖ ≤ 1)
    (q : Polynomial (MvPolynomial ι ℤ)) (A B : ι → R) (x e : R) (he : ‖e‖ < 1)
    (hx : (q.map (poly A)).eval x = 0)
    (hd : ∀ i, e * (((derivative q).map (poly A)).eval x)^2 ∣ B i - A i) :
    ∃ y, (q.map (poly B)).eval y = 0 ∧ e ∣ y - x := by
  let d := ((derivative q).map (poly A)).eval x
  let c := e * d^2
  have heval (g : Polynomial (MvPolynomial ι ℤ)) :
      c ∣ (g.map (poly B)).eval x - (g.map (poly A)).eval x := by
    let f := Ideal.Quotient.mk (Ideal.span {c})
    have iff (u v) : f u = f v ↔ c ∣ u - v :=
      Ideal.Quotient.eq.trans Ideal.mem_span_singleton
    rw [← iff, ← eval_map_apply, ← eval_map_apply, map_map, map_map,
      comp_poly f (show ∀ i, f (B i) = f (A i) from fun i => (iff ..).mpr (hd i)),
      comp_poly f (A := A) (fun _ => rfl)]
  obtain ⟨z,hz⟩ := heval (derivative q)
  have hu : IsUnit (1 + e * (d*z)) := by
    rw [← sub_neg_eq_add]
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_neg]
    exact (norm_mul_le ..).trans_lt <|
      (mul_le_of_le_one_right (norm_nonneg _) (h _)).trans_lt he
  have hd' : (derivative (q.map (poly B))).eval x ∣ d := by
    rw [derivative_map, show ((derivative q).map (poly B)).eval x = d * (1 + e * (d*z)) from by
      rw [sub_eq_iff_eq_add.mp hz]; change e * d^2 * z + d = _; ring]
    simpa using mul_dvd_mul_left d (hu.dvd (a := 1))
  apply correct h _ x e he
  refine dvd_trans (mul_dvd_mul_left e (pow_dvd_pow_of_dvd hd' _)) ?_
  simpa only [hx, sub_zero] using heval q

open PowerSeries (Tate)
open PowerSeries.Tate

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ℂ_[p]
local notation "R" => localRing K
local notation "T" => Tate K 1
local notation "j" => algebraMap K T

lemma step_size [Finite ι] (u : ι → K) {r : ℝ} (hr : 0 < r)
    (h : ∀ i, ‖u i‖ ≤ r) : ∃ δ : K, 0 < ‖δ‖ ∧ ‖δ‖ ≤ r ∧ ∀ i, ‖u i‖ ≤ ‖δ‖ := by
  obtain ⟨v,hv,hv'⟩ := NormedField.exists_norm_lt K hr
  let f : Option ι → K := fun i => i.elim v u
  let := Fintype.ofFinite ι
  obtain ⟨i,_,m⟩ := Finset.univ.exists_max_image (fun i => ‖f i‖) Finset.univ_nonempty
  refine ⟨_,hv.trans_le (m none (Finset.mem_univ _)), ?_, fun a => m (some a) (Finset.mem_univ _)⟩
  cases i with
  | none => exact hv'.le
  | some a => exact h a

abbrev left : T →ₐ[K] K := Tate.eval (x := 0) (by simp)
abbrev right : T →ₐ[K] K := Tate.eval (x := 1) (by simp)

def segment (a b : K) : T := j a + j (b-a) * var

/-- Apply to the straight line from a to b. Realize the needed
divisibility with e = δ times the variable, δ chosen of appropriate
size. Thus the resulting root path starts at our given root, and
has controlled endpoint. -/
lemma bridge [Finite ι]
    {a b : ι → K} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, dist (b i) (a i) < 1)
    {x : K} (hx : ‖x‖ ≤ 1) (q : Polynomial (MvPolynomial ι ℤ))
    (root : (q.map (poly a)).eval x = 0)
    {η r : ℝ} (hη : 0 < η) (hd : η ≤ ‖(derivative (q.map (poly a))).eval x‖)
    (hr : 0 < r) (hr' : r < 1) (near : ∀ i, dist (b i) (a i) ≤ r * η^2) :
    ∃ Y : T, (q.map (poly (fun i => segment (a i) (b i)))).eval Y = 0 ∧
      left Y = x ∧ dist (right Y) x ≤ r := by
  rw [derivative_map] at hd
  let d := ((derivative q).map (poly a)).eval x
  have pos : 0 < ‖d‖ := hη.trans_le hd
  obtain ⟨δ,posδ,sz,bnd⟩ := step_size (fun i => (b i - a i) / d^2) hr (fun i => by
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos pos _), ← dist_eq_norm]
    exact (near i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hη.le hd _) hr.le))
  let A i : R := ⟨_, const_mem (ha i)⟩
  let B i : R := ⟨segment (a i) (b i), mem_localRing (ha i)
    (by simpa [segment, dist_eq_norm, -map_sub] using hb i)⟩
  have he : ‖j δ * var‖ < 1 := by simpa using sz.trans_lt hr'
  let e : R := ⟨_, small_mem he⟩
  let y : R := ⟨_, const_mem hx⟩
  let f := (localRing K).subtype
  have map (g : Polynomial (MvPolynomial ι ℤ)) :
      f ((g.map (poly A)).eval y) = j ((g.map (poly a)).eval x) := by
    rw [← eval_map_apply, ← eval_map_apply, map_map, map_map,
      comp_poly f (A := A) (B := j ∘ a) (fun _ => rfl),
      comp_poly j (A := a) (B := j ∘ a) (fun _ => rfl)]
    rfl
  have inj : Function.Injective f := Subtype.val_injective
  obtain ⟨z,hz,u,hu⟩ := deform local_bound q A B y e he
    (inj <| by rw [map, root, map_zero, map_zero]) (fun i => by
      let t := (b i - a i) / d^2 / δ
      have ht : ‖t‖ ≤ 1 := by
        unfold t; rw [norm_div, div_le_one posδ]; exact bnd i
      refine ⟨⟨_,const_mem ht⟩, inj ?_⟩
      rw [map_sub, map_mul, map_mul, map_pow, map]
      change segment .. - j (a i) = j δ * var * (j d)^2 * j t
      have fact : b i - a i = δ * d^2 * t := by
        unfold t; field_simp [norm_pos_iff.mp posδ, norm_pos_iff.mp pos]
      rw [segment, fact, map_mul, map_mul, map_pow]; ring)
  apply_fun f at hu
  rw [map_sub, map_mul] at hu
  change f z - j x = j δ * var * f u at hu
  refine ⟨f z, ?_, ?_, ?_⟩
  · apply_fun f at hz
    rwa [← eval_map_apply, map_map,
      comp_poly f (A := B) (B := fun i => segment (a i) (b i)) (fun _ => rfl),
      map_zero] at hz
  · apply_fun left at hu
    simpa [left, sub_eq_zero] using hu
  · rw [dist_eq_norm]
    have hx' : right (j x) = x := by simp
    rw [← hx', ← map_sub, hu]
    refine (norm_eval_le ..).trans ?_
    rw [norm_mul, norm_mul, norm_var, mul_one, norm_algebraMap']
    exact (mul_le_of_le_one_right (norm_nonneg _) (local_bound u)).trans sz

/-! ## Conjugacy of endpoints -/

variable {κ : Type}

/-- Two specializations from a domain that are independent on a
tuple are conjugate on that tuple, a finite collection of other
functions algebraic over that tuple, and a constant marker. -/
lemma endpoints [Finite ι] [Finite κ]
    {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D]
    (A : ι → D) (Y : κ → D) (t : D) (ht : IsAlgebraic ℚ t)
    (hy : ∀ i, ∃ q : Polynomial (MvPolynomial ι ℤ), q ≠ 0 ∧
      (q.map (poly A)).eval (Y i) = 0)
    (e : PadicAlgEquiv p) (l r : D →+* K)
    (al : AlgebraicIndependent ℚ (l ∘ A))
    (ar : AlgebraicIndependent ℚ (r ∘ A)) :
    ∃ g : K ≃ₐ[ℚ] K, (∀ i, g (l (A i)) = r (A i)) ∧
      (∀ i, g (l (Y i)) = r (Y i)) ∧ g (l t) = r t := by
  let := (poly A).toAlgebra
  let B := MvPolynomial ι ℤ
  have up (x : D) (h : IsAlgebraic ℚ x) : IsAlgebraic B x := by
    have := (IsFractionRing.isAlgebraic_iff' ℤ ℤ ℚ).mp inferInstance
    exact (h.restrictScalars ℤ).extendScalars (Int.cast_injective (α := B))

  let S := insert t (Set.range A ∪ Set.range Y)
  have sf : S.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert _
  let F := Algebra.adjoin ℚ S
  have : Algebra.FiniteType ℚ F :=
    F.fg_iff_finiteType.mp ⟨sf.toFinset, by rw [sf.coe_toFinset]⟩
  have alg (x : D) (hx : x ∈ F) : IsAlgebraic B x := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with h|⟨i,rfl⟩|⟨i,rfl⟩
      · exact h.symm ▸ up t ht
      · rw [← show algebraMap B D (MvPolynomial.X i) = A i from MvPolynomial.aeval_X ..]
        exact isAlgebraic_algebraMap _
      · obtain ⟨q,n,h⟩ := hy i
        exact ⟨q,n,(eval_map_algebraMap ..).symm.trans h⟩
    | algebraMap => exact up _ (isAlgebraic_algebraMap _)
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂

  let f (f : D →+* K) := e.symm.toAlgHom.comp (f.toRatAlgHom.comp F.val)
  have inj (u : D →+* K) (au : AlgebraicIndependent ℚ (u ∘ A)) :
      Function.Injective (f u) := by
    have bu : Function.Injective (poly (u ∘ A)) := by
      -- ℤ action diamond
      unfold poly
      rw [Subsingleton.elim (Ring.toIntAlgebra K) (inferInstance : Algebra ℤ K)]
      exact au.restrictScalars (Int.cast_injective (α := ℚ))
    refine (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext ?_
    by_contra n
    have zero : u x.val = 0 := e.symm.injective (hx.trans (map_zero _).symm)
    obtain ⟨q,ne,d⟩ := (alg x x.property).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
    have dv : u x ∣ (u.comp (poly A)) q := map_dvd u d
    rw [zero, zero_dvd_iff, comp_poly u (B := u ∘ A) (fun _ => rfl)] at dv
    exact ne (bu (dv.trans (map_zero _).symm))
  obtain ⟨g,hg⟩ := Groups.conjugate_embeddings (inj l al) (inj r ar)
  let g' := e.symm.trans (g.trans e)
  have good (x : D) (hx : x ∈ S) : g' (l x) = r x :=
    (congrArg e (hg ⟨x, Algebra.subset_adjoin hx⟩)).trans (e.apply_symm_apply _)
  exact ⟨g',
    fun i => good _ (Or.inr (Or.inl ⟨i,rfl⟩)),
    fun i => good _ (Or.inr (Or.inr ⟨i,rfl⟩)),
    good _ (Or.inl rfl)⟩

end Transport

open Transport
open PowerSeries (Tate)

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ℂ_[p]

/-- Controlled transport along a near move. -/
public lemma transport {ι κ : Type} [Finite ι] [Finite κ]
    (e : PadicAlgEquiv p)
    {a b : ι → K} (aa : AlgebraicIndependent ℚ a) (ab : AlgebraicIndependent ℚ b)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, dist (b i) (a i) < 1)
    {η r : ℝ} (hη : 0 < η) (hr : 0 < r) (hr' : r < 1)
    (near : ∀ i, dist (b i) (a i) ≤ r * η^2)
    {x : κ → K} (hx : ∀ i, ‖x i‖ ≤ 1)
    (root : ∀ i, ∃ q : Polynomial (MvPolynomial ι ℤ),
      let Q := q.map (MvPolynomial.aeval a).toRingHom
      Q.eval (x i) = 0 ∧ η ≤ ‖(derivative Q).eval (x i)‖)
    (t : K) (ht : IsAlgebraic ℚ t) :
    ∃ g : K ≃ₐ[ℚ] K, g t = t ∧ (∀ i, g (a i) = b i) ∧
      ∀ i, dist (g (x i)) (x i) ≤ r := by
  have eq : poly a = (MvPolynomial.aeval a).toRingHom := by
    ext <;> simp [poly]
  rw [←eq] at root
  choose q z d using root
  choose Y hy yl yr using fun i =>
    bridge ha hb (hx i) (q i) (z i) hη (d i) hr hr' near
  let A i := Transport.segment (a i) (b i)
  have la : left.toRingHom ∘ A = a := by funext i; simp [A, Transport.segment, left]
  have ra : right.toRingHom ∘ A = b := by funext i; simp [A, Transport.segment, right]
  have n i : q i ≠ 0 := fun h => hη.not_ge (by simpa [h] using d i)
  let j := algebraMap K (Tate K 1)
  let := (j.comp (algebraMap ℚ K)).toAlgebra
  obtain ⟨g,gA,gY,gt⟩ := endpoints A Y (j t) (ht.algHom j.toRatAlgHom)
    (fun i => ⟨q i,n i,hy i⟩) e left.toRingHom right.toRingHom
    (by rwa [la]) (by rwa [ra])
  refine ⟨g, by simpa [j] using gt, fun i => ?_, fun i => ?_⟩
  · rw [← la, ← ra]
    exact gA i
  · have h : g (x i) = right (Y i) := by rw [← yl]; exact gY i
    rw [h]; exact yr i

end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula
