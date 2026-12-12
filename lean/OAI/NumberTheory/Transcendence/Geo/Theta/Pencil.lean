module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Smoothing

/-!
# Spreading a pencil

Given a center `c` (a tuple of scalars) and an algebraically independent endpoint
`e`, we interpolate linearly in a DVR with coefficient field. For finitely many
elements algebraic over the interpolated tuple, we can spread over a smooth algebra,
the elements remaining algebraic. The parameter of interpolation and the endpoint
will be smooth coordinates. Used for constructing an algebraic base realizing
algebraic functions near a point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Smoothing

open Polynomial

variable {R S D : Type} [CommRing R] [CommRing S] [CommRing D]

/-- `IsAlgebraic` for an explicit map. -/
def Alg (f : R →+* S) (x : S) : Prop :=
  letI := f.toAlgebra
  IsAlgebraic R x

lemma alg_iff {f : R →+* S} {x : S} :
    Alg f x ↔ ∃ p : R[X], p ≠ 0 ∧ p.eval₂ f x = 0 := Iff.rfl

lemma Alg.map {f : R →+* S} {x : S} (h : Alg f x) (g : S →+* D) :
    Alg (g.comp f) (g x) := by
  obtain ⟨p,hp,h⟩ := alg_iff.mp h
  exact alg_iff.mpr ⟨p,hp,by rw [← hom_eval₂, h, map_zero]⟩

lemma Alg.eq [IsDomain R] [IsDomain S] {f : R →+* S} {x y : S}
    (hx : Alg f x) (hy : Alg f y)
    (g : S →+* D) (hi : Function.Injective (g.comp f)) (he : g x = g y) :
    x = y := by
  let := f.toAlgebra
  have h : IsAlgebraic R (x-y) := IsAlgebraic.sub hx hy
  by_contra hn
  obtain ⟨r,hr,hd⟩ := h.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hn))
  apply hr
  apply hi
  rw [map_zero, ← zero_dvd_iff]
  simpa [he] using! (_root_.map_dvd g hd)

lemma Alg.simple [IsAddTorsionFree R] {f : R →+* S} {x : S}
    (hx : Alg f x) (hf : Function.Injective f) :
    ∃ p : R[X], p ≠ 0 ∧ p.eval₂ f x = 0 ∧ (derivative p).eval₂ f x ≠ 0 := by
  obtain ⟨p,⟨hp,h⟩,hm⟩ := (wellFounded_lt.onFun (f := degree)).has_min
    {p : R[X] | p ≠ 0 ∧ p.eval₂ f x = 0} (alg_iff.mp hx)
  refine ⟨p, hp, h, fun hd => ?_⟩
  by_cases hz : derivative p = 0
  · have he := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hz)
    rw [he, eval₂_C] at h
    exact hp (he.trans (by rw [show p.coeff 0 = 0 from hf (h.trans (map_zero f).symm), map_zero]))
  · exact hm _ ⟨hz, hd⟩ (degree_derivative_lt hp)

variable {σ ι k K : Type} [Field k] [Field K]

local notation "ev" => MvPolynomial.eval₂Hom
local notation "Y" => MvPolynomial.X
local notation "incl" => MvPolynomial.C

/-- Interpolate. -/
def line (t x y : R) := x + t * (y - x)

lemma line_map (t x y : R) (f : R →+* S) :
    f (line t x y) = line (f t) (f x) (f y) := by simp [line]

variable [Algebra k K] [Algebra K D]

def pencil (t : D) (c e : σ → K) : MvPolynomial σ k →+* D :=
  ev ((algebraMap K D).comp (algebraMap k K))
    (fun j => line t (algebraMap K D (c j)) (algebraMap K D (e j)))

variable [IsDomain D] {ε : D →ₐ[K] K} {t : D}

lemma pencil_injective (h : Parameter ε t)
    (c e : σ → K) (he : Function.Injective (ev (algebraMap k K) e)) :
    Function.Injective (pencil (k := k) t c e) := by
  let p := ev (C.comp (algebraMap k K)) (fun j => line X (C (c j)) (C (e j)))
  rw [show pencil t c e = (spec t (.id K)).comp p from
    MvPolynomial.ringHom_ext (by simp [pencil,p]) (by simp [pencil,p,line_map])]
  refine (h.spec_injective (i := .id K) Function.injective_id).comp ?_
  have ep : ev (algebraMap k K) e = (evalRingHom 1).comp p :=
    MvPolynomial.ringHom_ext (by simp [p]) (by simp [p, line])
  rw [ep] at he
  exact Function.Injective.of_comp he

theorem pencil_spread [CharZero k] [Finite σ] [Finite ι]
    (h : Parameter ε t)
    (c e : σ → K) (he : Function.Injective (ev (algebraMap k K) e))
    (x : ι → D) (hx : ∀ j, Alg (pencil (k := k) t c e) (x j)) :
    ∃ (A : Type) (_ : CommRing A) (y : MvPolynomial σ k →+* A)
      (w : Option σ → A) (a : ι → A) (φ : A →+* D),
      φ.comp y = pencil t c e ∧ (∀ j, φ (a j) = x j) ∧
      (∀ j, Alg y (a j)) ∧
      (ev (y.comp incl) w).Smooth ∧
      ∀ (j : σ) (b : k), c j = algebraMap k K b →
        y (Y j) = line (w none) (y (incl b)) (w (some j)) := by
  -- Choose equations and apply smoothing to arrange lift after getting constants.
  choose p hp hr hd using fun j => (hx j).simple (pencil_injective h c e he)
  obtain ⟨s,hs,L⟩ := h.lift _ p x hr hd
  let : Algebra ℚ (MvPolynomial σ k) := Algebra.compHom _ (Rat.castHom k)
  obtain ⟨R,_,g,i,hg,hig,hi,hits⟩ := constants he (hs.union (Set.finite_range c))
  choose b hb using fun j => hits (Set.mem_union_right s (Set.mem_range_self j))
  let ℓ := ev (C.comp (g.comp incl))
    (fun j => line X (C (b j)) (C (g (Y j))))
  have hiC (r) : i (g (incl r)) = algebraMap k K r := by
    simpa using DFunLike.congr_fun hig (incl r)
  have hiY (j) : i (g (Y j)) = e j := by
    simpa using DFunLike.congr_fun hig (Y j)
  have hl : (spec t i).comp ℓ = pencil t c e := MvPolynomial.ringHom_ext
    (by simp [ℓ, pencil, hiC]) (by simp [ℓ, pencil, line_map, hb, hiY])
  obtain ⟨A,_,f,a,φ,hf,hφ,ha,hx⟩ := L R _ i ℓ hi (Set.subset_union_left.trans hits) hl
  -- Verify.
  let w := Option.elim' (f X) (fun j => f (C (g (Y j))))
  refine ⟨A, _, f.comp ℓ, w, a, φ, by rw [← RingHom.comp_assoc, hφ, hl],
    hx, fun j => alg_iff.mpr ⟨_, hp j, ha j⟩, ?_, ?_⟩
  · have ew : ev ((f.comp ℓ).comp incl) w =
        (f.comp (mapRingHom g)).comp (MvPolynomial.optionEquivLeft k σ).toAlgHom.toRingHom := by
      refine MvPolynomial.ringHom_ext (by simp [ℓ]) ?_
      rintro (_|j) <;> simp [w]
    rw [ew]
    exact RingHom.Smooth.comp
      (.of_bijective (MvPolynomial.optionEquivLeft k σ).bijective)
      ((smooth_map hg).comp hf)
  · intro j u hu
    have hb' : b j = g (incl u) := hi (by rw [hb, hu, hiC])
    simp [w, ℓ, line_map, hb']

end OAI.NumberTheory.Transcendence.Smoothing
