module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Ideals
public import Mathlib.RingTheory.Localization.Ideal

/-!
Locality of ideal membership in quotients by powers of the parameter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip


namespace Ferry

variable {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {t : R} (f : Ferry t S)

lemma dvd_residue {x : S} : f.lift t ∣ x ↔ f.residue x = 0 := by
  rw [← Ideal.mem_span_singleton, ← f.ker, RingHom.mem_ker]

lemma write (x : S) : ∃ r : R, ∃ y : S, x = f.lift r + f.lift t * y := by
  obtain ⟨r,hr⟩ := reduce_surj t (f.residue x)
  have : f.lift t ∣ x - f.lift r := by rw [dvd_residue, map_sub, round, hr, sub_self]
  obtain ⟨y,hy⟩ := this
  exact ⟨r, y, sub_eq_iff_eq_add'.mp hy⟩

lemma lift_dvd {r : R} : f.lift t ∣ f.lift r ↔ t ∣ r := by
  rw [dvd_residue, round, reduce_zero]

section
variable [Algebra R R'] (g : Ferry (algebraMap R R' t) S')
  (b : S →+* S') (hb : ∀ x, b (f.lift x) = g.lift (algebraMap R R' x))
  (M : Submonoid R) [IsLocalization M R']
include hb

lemma clear_one {x : S} (hx : b (f.lift t) ∣ b x) :
    ∃ m : M, f.lift t ∣ f.lift m * x := by
  obtain ⟨r,y,rfl⟩ := f.write x
  rw [map_add, map_mul, dvd_add_left (dvd_mul_right _ _), hb, hb, g.lift_dvd,
      ← Ideal.mem_span_singleton, ← map_principal] at hx
  obtain ⟨m,hm,e⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M _ _ _).mp hx
  refine ⟨⟨m,hm⟩, ?_⟩
  rw [mul_add, ← map_mul]
  exact dvd_add (f.lift_dvd.mpr (Ideal.mem_span_singleton.mp e))
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

lemma clear (ht : IsLeftRegular (b (f.lift t))) {n : ℕ} {x : S}
    (hx : b (f.lift t)^n ∣ b x) : ∃ m : M, f.lift t ^ n ∣ f.lift m * x := by
  induction n generalizing x with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    rw [pow_succ'] at hx ⊢
    obtain ⟨m,y,hy⟩ := f.clear_one g b hb M ((dvd_mul_right _ _).trans hx)
    have : b (f.lift t)^n ∣ b y := by
      obtain ⟨w,e⟩ := dvd_mul_of_dvd_right hx (b (f.lift m))
      rw [← map_mul, hy, map_mul, mul_assoc] at e
      exact ⟨w, ht e⟩
    obtain ⟨s,hs⟩ := ih this
    refine ⟨s*m, ?_⟩
    rw [Submonoid.coe_mul, map_mul, mul_assoc, hy, mul_left_comm]
    exact mul_dvd_mul_left _ hs

lemma dens_one (x : S') : ∃ m : M, ∃ y : S, b (f.lift t) ∣ b (f.lift m) * x - b y := by
  obtain ⟨r,v,rfl⟩ := g.write x
  obtain ⟨⟨s,m⟩,e⟩ := IsLocalization.surj M r
  change r * algebraMap R R' m = algebraMap R R' s at e
  rw [mul_comm] at e
  refine ⟨m, f.lift s, ?_⟩
  rw [hb, hb, mul_add, ← map_mul, e, hb, add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma dens (n : ℕ) (x : S') :
    ∃ m : M, ∃ y : S, b (f.lift t)^n ∣ b (f.lift m) * x - b y := by
  induction n generalizing x with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    obtain ⟨m,y,v,e⟩ := f.dens_one g b hb M x
    obtain ⟨s,z,hz⟩ := ih v
    refine ⟨s*m, f.lift s * y + f.lift t * z, ?_⟩
    rw [pow_succ', Submonoid.coe_mul, map_mul, map_mul, mul_assoc,
        map_add, map_mul, map_mul, ← sub_sub, ← mul_sub, e,
        mul_left_comm, ← mul_sub]
    exact mul_dvd_mul_left _ hz

lemma dens_ideal (n : ℕ) {J : Ideal S} {x : S'} (hx : x ∈ Ideal.map b J) :
    ∃ m : M, ∃ y ∈ J,
      reduce (b (f.lift t)^n) (b (f.lift m) * x) = reduce _ (b y) := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x,hx,rfl⟩ := hx
    exact ⟨1,x,hx,by simp⟩
  | zero => exact ⟨1,0,J.zero_mem,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,u,hu,e⟩ := hx
    obtain ⟨s,v,hv,e'⟩ := hy
    refine ⟨s*m, _, J.add_mem (J.mul_mem_left (f.lift s) hu) (J.mul_mem_left (f.lift m) hv), ?_⟩
    rw [mul_add, map_add, map_add, map_add, Submonoid.coe_mul, map_mul f.lift, map_mul b]
    congr 1
    · rw [mul_assoc, map_mul, e, map_mul b, map_mul]
    · rw [mul_assoc, mul_left_comm, map_mul, e', map_mul b, map_mul]
  | smul r x _ hx =>
    obtain ⟨m,u,hu,e⟩ := hx
    obtain ⟨s,y,hy⟩ := f.dens g b hb M n r
    rw [← reduce_zero, map_sub, sub_eq_zero] at hy
    refine ⟨s*m, _, J.mul_mem_left y hu, ?_⟩
    rw [smul_eq_mul, Submonoid.coe_mul, map_mul f.lift, map_mul b, mul_mul_mul_comm _ _ r,
        map_mul, hy, e, map_mul b, map_mul]

lemma clear_ideal (ht : IsLeftRegular (b (f.lift t))) {n : ℕ}
    {J : Ideal S} (hj : f.lift t ^ n ∈ J) {x : S} (hx : b x ∈ Ideal.map b J) :
    ∃ m : M, f.lift m * x ∈ J := by
  obtain ⟨m,y,hy,e⟩ := f.dens_ideal g b hb M n hx
  rw [← map_mul b, ← sub_eq_zero, ← map_sub, reduce_zero, ← map_sub] at e
  obtain ⟨s,hs⟩ := f.clear g b hb M ht e
  have : f.lift s * (f.lift m * x - y) ∈ J := Ideal.mem_of_dvd J hs hj
  refine ⟨s*m, ?_⟩
  rw [mul_sub, ← mul_assoc] at this
  rw [Submonoid.coe_mul, map_mul]
  simpa using J.add_mem this (J.mul_mem_left (f.lift s) hy)

end

lemma of_prime {n : ℕ} {J : Ideal S} (hj : f.lift t ^ n ∈ J) {x : S}
    (h : ∀ (P : Ideal R) [P.IsPrime], ∃ m : P.primeCompl, f.lift m * x ∈ J) :
    x ∈ J := by
  let I := residual x J
  have hl : f.land I = ⊤ := by
    by_contra e
    obtain ⟨P,hp,hp'⟩ := Ideal.ne_top_iff_exists_maximal.mp e
    obtain ⟨m,hm⟩ := h P
    rw [mul_comm] at hm
    apply m.property
    exact hp' (f.mem_land.mpr (Ideal.mem_sup_left hm))
  rw [← Ideal.span_singleton_one] at hl
  have c := f.central hl
  rw [map_one, Ideal.span_singleton_one] at c
  have e := Ideal.sup_pow_eq_top (n := n) c
  have ht : Ideal.span {f.lift t ^ n} ≤ I :=
    (I.span_singleton_le_iff_mem).mpr (J.mul_mem_left x hj)
  rw [Ideal.span_singleton_pow, sup_eq_left.mpr ht] at e
  have : 1 ∈ I := by rw [e]; trivial
  rwa [mem_residual, mul_one] at this

/-- Cleared version of `Approx`. -/
structure Cleared (K : Ideal S) (d : R) (i : ℕ) (M : Submonoid R) : Prop where
  le (x : S) : x ∈ K → ∃ m : M, f.lift m * x ∈ Ideal.span {f.lift d}
  mem : ∃ m : M, f.lift m * (f.lift d * f.lift t ^ i) ∈ K

variable {K : Ideal S} {d : R} {i n : ℕ}

lemma of_cleared (hk : f.lift t ^ n ∈ K) (hd : d ∣ t^n)
    (h : ∀ (P : Ideal R) [P.IsPrime], f.Cleared K d i P.primeCompl) :
    f.Approx K d i := by
  have ht : f.lift t ^ n ∈ Ideal.span {f.lift d} := by
    rw [← map_pow]
    exact Ideal.mem_span_singleton.mpr (map_dvd f.lift hd)
  exact
    { le := fun x hx => f.of_prime ht fun P _ => (h P).le x hx
      mem := f.of_prime hk fun P _ => (h P).mem }

lemma cleared_of_local [Algebra R R'] (M : Submonoid R) [IsLocalization M R']
    (hk : f.lift t ^ n ∈ K) (hd : d ∣ t^n) {t' : R'} (g : Ferry t' S')
    (e : algebraMap R R' t = t') (ht : IsLeftRegular (g.lift t'))
    (b : S →+* S') (hb : ∀ x, b (f.lift x) = g.lift (algebraMap R R' x))
    (h : g.Approx (Ideal.map b K) (algebraMap R R' d) i) :
    f.Cleared K d i M := by
  subst t'
  rw [← hb] at ht
  constructor
  · intro x hx
    have hd' : f.lift t ^ n ∈ Ideal.span {f.lift d} := by
      rw [← map_pow]
      exact Ideal.mem_span_singleton.mpr (map_dvd f.lift hd)
    apply f.clear_ideal g b hb M ht hd'
    rw [map_principal, hb]
    exact h.le (Ideal.mem_map_of_mem _ hx)
  · apply f.clear_ideal g b hb M ht hk
    rw [map_mul, map_pow, hb, hb]
    exact h.mem
