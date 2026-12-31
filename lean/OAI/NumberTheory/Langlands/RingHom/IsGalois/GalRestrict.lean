module

public import OAI.NumberTheory.Langlands.RingHom.Explicit

/-!
# Restriction maps along commutative squares

The source Galois group acts transitively on embeddings out of a Galois field;
the target Galois group acts transitively on embeddings into a Galois field.
Consequently a commutative square with Galois left edge defines a restriction
map on automorphism groups.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RingHom.IsGalois
open _root_.RingHom
open Langlands

variable {K L M : Type*} [Field K] [Field L] [Field M]
variable {f : K →+* L}

theorem exists_pre (h : f.IsGalois) (i j : L →+* M)
    (he : i.comp f = j.comp f) : ∃ g : f.Gal, ∀ x, i (g x) = j x := by
  let := f.toAlgebra
  let := i.toAlgebra
  let := (i.comp f).toAlgebra
  let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : _root_.IsGalois K L := h
  let a : L →ₐ[K] M := { j with commutes' := DFunLike.congr_fun he.symm }
  exact ⟨a.restrictNormal' L, a.restrictNormal_commutes L⟩

theorem exists_post (h : f.IsGalois) (k : K →+* M) (i j : M →+* L)
    (hi : i.comp k = f) (hj : j.comp k = f) : ∃ g : f.Gal, ∀ x, g (i x) = j x := by
  let := f.toAlgebra
  let := k.toAlgebra
  let := i.toAlgebra
  let : IsScalarTower K M L :=
    IsScalarTower.of_algebraMap_eq (DFunLike.congr_fun hi.symm)
  have : _root_.IsGalois K L := h
  let a : M →ₐ[K] L := { j with commutes' := DFunLike.congr_fun hj }
  exact ⟨AlgEquiv.ofBijective (a.liftNormal L) (AlgHom.normal_bijective K L L _),
    a.liftNormal_commutes L⟩

variable {K' L' : Type*} [Field K'] [Field L'] (h : f.IsGalois)
variable (f' : K' →+* L') (i : K →+* K') (j : L →+* L')
variable (sq : j.comp f = f'.comp i)

include h sq

private theorem restrict_exists (g : f'.Gal) :
    ∃ r : f.Gal, ∀ x, j (r x) = g (j x) :=
  h.exists_pre j (g.toRingHom.comp j) <| by
    ext x
    change j (f x) = g (j (f x))
    have : j (f x) = f' (i x) := DFunLike.congr_fun sq x
    rw [this, g.fix]

/-- Restriction along a commutative square of embeddings. -/
def restrict : f'.Gal →* f.Gal where
  toFun g := (h.restrict_exists f' i j sq g).choose
  map_one' := by
    ext x
    apply j.injective
    rw [(h.restrict_exists f' i j sq 1).choose_spec]
    rfl
  map_mul' g g' := by
    ext x
    apply j.injective
    rw [Gal.mul_apply, (h.restrict_exists f' i j sq (g * g')).choose_spec,
      (h.restrict_exists f' i j sq g).choose_spec, (h.restrict_exists f' i j sq g').choose_spec,
      Gal.mul_apply]

theorem map_restrict (g : f'.Gal) (x : L) :
    j ((h.restrict f' i j sq) g x) = g (j x) :=
  (h.restrict_exists f' i j sq g).choose_spec x

theorem restrict_surjective (h' : f'.IsGalois) (hi : Function.Surjective i) :
    Function.Surjective (h.restrict f' i j sq) := by
  intro g
  let e := RingEquiv.ofBijective i ⟨i.injective, hi⟩
  let k : K' →+* L := f.comp e.symm.toRingHom
  have hk : j.comp k = f' := by
    ext x
    change (j.comp f) (e.symm x) = f' x
    rw [sq]
    change f' (e (e.symm x)) = f' x
    rw [RingEquiv.apply_symm_apply]
  obtain ⟨r, hr⟩ := h'.exists_post k j (j.comp g.toRingHom) hk <| by
    ext x
    change j (g (f (e.symm x))) = f' x
    rw [g.fix]
    exact DFunLike.congr_fun hk x
  refine ⟨r, ?_⟩
  ext x
  apply j.injective
  rw [map_restrict]
  exact hr x

theorem restrict_injective (hj : Function.Surjective j) :
    Function.Injective (h.restrict f' i j sq) := by
  intro g g' he
  ext x
  obtain ⟨x, rfl⟩ := hj x
  rw [← h.map_restrict f' i j sq g x, ← h.map_restrict f' i j sq g' x, he]

end OAI.NumberTheory.Langlands.RingHom.IsGalois
