module

public import OAI.NumberTheory.Langlands.RingHom.IsGalois.GalRestrict

/-! Towers as explicit embeddings, degree and automorphisms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RingHom
open _root_.RingHom
open Langlands

open Function

variable {K L M : Type*} [Field K] [Field L] [Field M]
  {f : K →+* L}

theorem Finite.degree_pos (hf : f.Finite) : 0 < f.degree := by
  let := f.toAlgebra
  have : FiniteDimensional K L := hf
  exact Module.finrank_pos (R := K) (M := L)

theorem degree_eq_one_iff : f.degree = 1 ↔ Surjective f := by
  let := f.toAlgebra
  change Module.finrank K L = 1 ↔ _
  rw [Algebra.finrank_eq_one_iff_bijective_algebraMap]
  exact ⟨fun h => h.surjective, fun h => ⟨f.injective,h⟩⟩

@[simp] theorem degree_id : (RingHom.id K).degree = 1 :=
  degree_eq_one_iff.mpr (fun x => ⟨x,rfl⟩)

theorem degree_comp (g : L →+* M) (f : K →+* L) :
    (g.comp f).degree = f.degree * g.degree := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (Module.finrank_mul_finrank K L M).symm

theorem IsGalois.comp_equiv (hf : f.IsGalois) (e : L ≃+* M) :
    (e.toRingHom.comp f).IsGalois := by
  let := f.toAlgebra
  let := (e.toRingHom.comp f).toAlgebra
  have : _root_.IsGalois K L := hf
  exact _root_.IsGalois.of_algEquiv
    ({ e with commutes' := fun _ => rfl } : L ≃ₐ[K] M)

theorem IsGalois.of_surjective (hs : Surjective f) : f.IsGalois := by
  have h : (algebraMap K K).IsGalois := by rw [isGalois_algebraMap]; infer_instance
  exact h.comp_equiv (RingEquiv.ofBijective f ⟨f.injective,hs⟩)

variable (i : K →+* M) (j : M →+* L) (eqn : j.comp i = f)

include eqn in
theorem IsGalois.tower (hf : f.IsGalois) : j.IsGalois := by
  let := f.toAlgebra
  let := i.toAlgebra
  let := j.toAlgebra
  have : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq (DFunLike.congr_fun eqn.symm)
  have : _root_.IsGalois K L := hf
  exact _root_.IsGalois.tower_top_of_isGalois K M L

/-- Embedding of automorphism groups in a tower. -/
def galIncl : j.Gal →* f.Gal where
  toFun g := Gal.mk _ g.toRingEquiv (fun x => by
    rw [← eqn]
    exact g.fix (i x))
  map_one' := Gal.ext fun _ => rfl
  map_mul' _ _ := Gal.ext fun _ => rfl

@[simp] theorem galIncl_apply (g : j.Gal) (x : L) :
    galIncl i j eqn g x = g x := rfl

theorem galIncl_injective : Injective (galIncl i j eqn) :=
  fun _ _ h => Gal.ext (by have e := DFunLike.congr_fun h; exact e)

theorem mem_range_galIncl (g : f.Gal) :
    g ∈ (galIncl i j eqn).range ↔ ∀ x, g (j x) = j x := by
  constructor
  · rintro ⟨s, rfl⟩ x; exact s.fix x
  · intro h; exact ⟨Gal.mk _ g.toRingEquiv h, Gal.ext fun _ => rfl⟩

theorem ker_restrict_eq (hi : i.IsGalois) :
    (hi.restrict f (.id _) j eqn).ker = (galIncl i j eqn).range := by
  ext g
  rw [MonoidHom.mem_ker, mem_range_galIncl]
  constructor
  · intro h x
    rw [← hi.map_restrict f (.id _) _ eqn, h]
    rfl
  · intro h
    ext x
    apply j.injective
    rw [IsGalois.map_restrict, h]
    rfl

theorem restrict_id_eq_galIncl (hf : f.IsGalois) :
    hf.restrict j i (.id _) eqn.symm = galIncl i j eqn := by
  ext g x
  exact hf.map_restrict j i (.id _) eqn.symm g x

end OAI.NumberTheory.Langlands.RingHom
