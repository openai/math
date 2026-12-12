module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIShafarevich
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIEquiv


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

open Arith

/-- It suffices to know Shafarevich finiteness for non-exceptional formats. -/
class Exceptions : Prop where
  reduce {K : Type} [Field K] [NumberField K]
    (h : ∀ P : Format, 0 < P.m → ¬ P.Exceptional → P.Shafarevich K) :
    ∀ P : Format, 0 < P.m → P.Shafarevich K

variable {P : Format}

section

open MvPolynomial
open scoped Matrix

class EquationTests : Prop where
  jac {P : Format} {K : Type} [Field K] (f : Eqns P K) :
    f.Good ↔ ∀ (L : Type) [Field L] (a : K →+* L)
      (x : P.J → L), x ≠ 0 → (∀ i, eval x (f.map a i) = 0) →
        LinearIndependent L (fun i j => eval x (pderiv j (f.map a i)))
  of_residue {P : Format} {R : Type} [CommRing R] [IsLocalRing R] (f : Eqns P R) :
    (f.map (IsLocalRing.residue R)).Good → f.Good
  lift {P : Format} {K : Type} [Field K] [CharZero K]
    (hm : 0 < P.m) (hd : ∀ i j, P.d i = P.d j)
    {f f' : Eqns P K} (hf : f.Good) (hf' : f'.Good) (g : GL P.J K) :
    f.Lift f' g ↔ ∃ A : GL P.I K, ∀ (x : P.J → K) i,
      eval (g.val *ᵥ x) (f' i) = (A.val *ᵥ fun j => eval x (f j)) i

end

variable {K : Type} [Field K]

section

variable [NumberField K] {f g : Eqns P K} {v : FinPlace K}

lemma Eqns.ProjEquiv.goodReduction (he : f.ProjEquiv g) (hf : f.GoodReduction v) :
    g.GoodReduction v := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨F, hF, (he.symm.map _).trans h⟩

/-- For example R can be the uncompleted local integers at v. -/
lemma Eqns.goodReduction_of_integral {R : Type} [CommRing R]
    (i : R →+* K) (h : ∀ x, v.abv (i x) ≤ 1) (F : Eqns P R)
    (hF : F.Good) (e : f.ProjEquiv (F.map i)) :
    f.GoodReduction v := by
  let j : R →+* Local.integers v.place.Completion :=
    ((algebraMap K v.place.Completion).comp i).codRestrict _ (fun x => by
      rw [Local.mem_integers, RingHom.comp_apply, Place.norm_algebraMap]
      exact h _)
  refine ⟨F.map j, hF.map _, ?_⟩
  have E := e.map (algebraMap K v.place.Completion)
  rw [← map_comp] at E ⊢
  exact E

end

namespace Format

variable {D D' : Eqns P K → Prop}

lemma FiniteClasses.mono (h : P.FiniteClasses D) (le : ∀ f, D' f → D f) :
    P.FiniteClasses D' :=
  have ⟨s, hs, hs'⟩ := h
  ⟨s, hs, fun f hf => hs' f (le f hf)⟩

lemma FiniteClasses.exists_projEquiv (h : P.FiniteClasses D)
    (f : ℕ → Eqns P K) (hf : ∀ n, D (f n)) :
    ∃ m n, m < n ∧ (f m).ProjEquiv (f n) := by
  obtain ⟨_, hs, h⟩ := h
  choose g hg he using fun n => h _ (hf n)
  have := hs.to_subtype
  obtain ⟨m,n,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i => Subtype.mk _ (hg i))
  replace e : (f m).ProjEquiv (f n) :=
    (he m).trans (by rw [(Subtype.mk.inj e)]; exact (he n).symm)
  rcases ne.lt_or_gt with l|l
  · exact ⟨_, _, l, e⟩
  · exact ⟨_, _, l, e.symm⟩

lemma finiteClasses_iff_seq : P.FiniteClasses D ↔
    ∀ f : ℕ → Eqns P K, (∀ n, D (f n)) → ∃ m n, m < n ∧ (f m).ProjEquiv (f n) := by
  refine ⟨FiniteClasses.exists_projEquiv, fun h => ?_⟩
  let q := Quotient.mk (⟨_, Eqns.equivalence_projEquiv⟩ : Setoid (Eqns P K))
  obtain ⟨s, hs, hq, e⟩ := (Set.surjOn_image q {x | D x}).exists_subset_injOn_image_eq
  refine ⟨s, ?_, ?_⟩
  · by_contra hn
    let z := Set.Infinite.natEmbedding s hn
    obtain ⟨m, n, lt, E⟩ := h (fun i => (z i).1) (fun i => hs (z i).2)
    exact lt.ne (z.injective (Subtype.ext
      (hq (z m).2 (z n).2 (Quotient.sound E))))
  · intro f hf
    obtain ⟨g, hg, eg⟩ := e.ge (Set.mem_image_of_mem q hf)
    exact ⟨g, hg, Quotient.exact eg.symm⟩

end Format

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
