module
public import OAI.NumberTheory.RankCircuits.XL.DL.Projection
public import OAI.NumberTheory.RankCircuits.XL.DL.Separation

/-!
# Modulation between labels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes}
variable {R : Type} [CommRing R]
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

namespace Strings

variable {S : Strings q}


theorem map_paint (S : Strings q) {A : Type*} [CommRing A]
    (f : R →+* A) (t : R) (g) :
    f (S.paint K t g) = S.paint K (f t) g :=
  (Polynomial.aeval_algHom_apply f.toIntAlgHom ..).symm

theorem Realized.echo_descend {f : R →+* K} {t : R} (h : S.Realized (f t))
    (inj : Function.Injective f) : Echo (S.paint K t) where
  one := inj (by rw [map_paint,map_natCast,h.echo.one])
  scalar' _ _ := inj (by rw [map_paint,map_paint,h.echo.scalar'])
  mult _ _ := inj (by
    rw [map_bite,map_mul]
    simp_rw [map_paint]
    exact h.echo.mult _ _)

theorem paint_congr (S : Strings q) {p t u : R} (h : p ∣ t - u) (g) :
    p ∣ S.paint K t g - S.paint K u g := by
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq] at h ⊢
  rw [map_paint,map_paint,h]

theorem choir_congr (S : Strings q) {V : Type} [AddCommGroup V] [Module R V]
    (r : Representation R (G q) V) {p t u : R} (h : p ∣ t - u)
    {x : V} (z : p • x = 0) :
    x ∈ choir r (S.paint K t) ↔ x ∈ choir r (S.paint K u) := by
  rw [mem_choir,mem_choir]
  refine forall_congr' fun g => ?_
  have k : S.paint K t g • x = S.paint K u g • x := by
    obtain ⟨c,e⟩ := S.paint_congr (K := K) h g
    rw [← sub_eq_zero,← sub_smul,e,mul_comm,mul_smul,z,smul_zero]
  rw [k]


variable {V : Type} [AddCommGroup V] [Module K V]

/-- A realized paint label on any nonzero choir vector forces the spectral point. -/
theorem Accord.point_of_choir {r : Representation K (G q) V}
    {t u : K} (h : S.Accord r t) (hu : S.Realized u)
    {x : V} (nx : x ≠ 0) (hx : x ∈ choir r (S.paint K u)) : t = u := by
  rw [mem_choir] at hx
  have e := hx 1
  rw [map_one,End.one_apply,hu.echo.one] at e
  have nz : whistle r x ≠ 0 := by rw [e]; exact smul_ne_zero (NeZero.ne _) nx
  refine (h.realized (x := x) (fun k => nz (whistle_flat k))).detect hu (funext fun g => ?_)
  refine smul_left_injective K nz ?_
  dsimp only
  rw [← h.sandwich,e,map_smul,map_smul,hx,smul_comm]

/-- Produce a joint painted vector for any finite tuple of accordant
commuting representations, none with nonzero flat vectors. -/
theorem joint_paints [Nontrivial V] {I : Type} [_root_.Finite I] {p : I → Primes}
    {S : ∀ i, Strings (p i)} {r : ∀ i, Representation K (G (p i)) V} {t : I → K}
    (accord : ∀ i, (S i).Accord (r i) (t i))
    (pair : ∀ i j, i ≠ j → ∀ g h, Commute (r i g) (r j h))
    (detect : ∀ i x, Flat (r i) x → x = 0) :
    ∃ x ≠ 0, ∀ i, x ∈ choir (r i) ((S i).paint K (t i)) := by
  suffices step : ∀ s : Finset I, ∃ x ≠ 0, ∀ i ∈ s,
      x ∈ choir (r i) ((S i).paint K (t i)) by
    let := Fintype.ofFinite I
    simpa only [mem_univ,forall_true_left] using step univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,nx⟩ := exists_ne (0 : V)
    exact ⟨x,nx,by simp⟩
  | @insert i s ni ih =>
    obtain ⟨x,nx,hx⟩ := ih
    obtain ⟨g,nz⟩ : ∃ g, whistle (r i) (r i g x) ≠ 0 := by
      by_contra! k
      exact nx (detect _ _ (flat_of_silent _ (isUnit_iff_ne_zero.mpr (NeZero.ne _)) k))
    refine ⟨_,nz,fun j mem => ?_⟩
    rcases mem_insert.mp mem with eq | k
    · subst j
      exact fun h => (accord i).sandwich h _
    · have c := pair _ _ (ne_of_mem_of_not_mem k ni)
      exact choir_map (choir_map (hx _ k) (fun _ => (c _ _).symm))
        (fun _ => (whistle_comm (c _)).symm)

end Strings

variable {V : Type} [AddCommGroup V] [Module R V]

/-- A useful obstruction lemma for changing labels on divisible p-primary
modules when tracking one extra operator in the spectrum.

Suppose the `k` spectrum on A is in 0 and the square roots of p.
If the spectrum on B excludes 0 (in the sense of a quadratic relation),
so does the spectrum on A. This uses coincident p-torsion.

When k is identically zero it says: A nonzero → B nonzero. -/
theorem modulate {A B : Submodule R V} {p : R} {k : End R V}
    (primary : ∀ x ∈ A, ∃ n : ℕ, p ^ n • x = 0)
    (aDiv : ∀ x ∈ A, ∃ y ∈ A, p • y = x)
    (bDiv : ∀ x ∈ B, ∃ y ∈ B, p • y = x)
    (stableA : ∀ x ∈ A, k x ∈ A)
    (stableB : ∀ x ∈ B, k x ∈ B)
    (common : ∀ x : V, p • x = 0 → (x ∈ A ↔ x ∈ B))
    (cubic : ∀ x ∈ A, k (k (k x)) = p • k x)
    (quad : ∀ x ∈ B, k (k x) = p • x) :
    ∀ x ∈ A, k (k x) = p • x := by
  have two (x) (hx : x ∈ A) (kx : k x = 0) (px : p • p • x = 0) : p • x = 0 := by
    obtain ⟨y,hy,d⟩ := bDiv _ ((common _ px).mp (A.smul_mem _ hx))
    have ky : p • k y = 0 := by rw [← map_smul,d,map_smul,kx,smul_zero]
    obtain ⟨z,hz,e⟩ := aDiv _ ((common _ ky).mpr (stableB y hy))
    have kz : p • k z = p • x := by rw [← map_smul,e,quad _ hy,d]
    have sub : p • (k z - x) = 0 := by rw [smul_sub,kz,sub_self]
    have w := quad _ ((common _ sub).mp (A.sub_mem (stableA z hz) hx))
    rwa [sub,map_sub,kx,sub_zero,cubic _ hz,kz] at w
  have all (x) (hx : x ∈ A) (kx : k x = 0) : p • x = 0 := by
    obtain ⟨n,e⟩ := primary x hx
    induction n generalizing x with
    | zero => rw [pow_zero,one_smul] at e; rw [e,smul_zero]
    | succ n ih =>
      rw [pow_succ,mul_smul] at e
      exact two x hx kx (ih _ (A.smul_mem p hx) (by rw [map_smul,kx,smul_zero]) e)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := aDiv x hx
  rw [map_smul,map_smul,← sub_eq_zero,← smul_sub]
  exact all _ (A.sub_mem (stableA _ (stableA _ hy)) (A.smul_mem _ hy))
    (by rw [map_sub,map_smul,cubic _ hy,sub_self])

end OAI.NumberTheory.RankCircuits.XL.DL
