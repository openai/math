module

public import OAI.NumberTheory.Langlands.RingHom.ExplicitEmb
public import OAI.NumberTheory.Langlands.RingHom.RingNorm
import Mathlib.RingTheory.Norm.Transitivity

/-! Algebraic norm as product for explicit embeddings. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RingHom
open _root_.RingHom
open Langlands

open Function

variable {K L M : Type*} [Field K] [Field L] [Field M]
  {f : K →+* L}

theorem algebraNorm_gal (hf : f.IsGalois) (fin : f.Finite)
    [Fintype f.Gal] (x : L) :
    f (f.algebraNorm x) = ∏ g : f.Gal, g x := by
  let := f.toAlgebra
  have : _root_.IsGalois K L := hf
  have : FiniteDimensional K L := fin
  refine (Algebra.norm_eq_prod_automorphisms K x).trans ?_
  exact Fintype.prod_equiv (show Gal(L/K) ≃ f.Gal from Equiv.refl _) _ _ (fun _ => rfl)

theorem normUnits_gal (hf : f.IsGalois) (fin : f.Finite)
    [Fintype f.Gal] (x : Lˣ) :
    Units.map f.toMonoidHom (f.normUnits x) =
      ∏ g : f.Gal, Units.map g.toRingHom.toMonoidHom x := by
  apply Units.ext
  exact (algebraNorm_gal hf fin x).trans (map_prod (Units.coeHom L)
    (fun g : f.Gal => Units.map g.toRingHom.toMonoidHom x) _).symm

variable [CharZero K] (f)

theorem algebraNorm_emb {i : K →+* M} (hi : i.Finite)
    {ι : Type*} [Fintype ι] (j : ι → (M →+* L)) (hj : Injective j)
    (he : ∀ a, (j a).comp i = f) (hc : Fintype.card ι = i.degree) (x : M) :
    f (i.algebraNorm x) = ∏ a, j a x := by
  let := i.toAlgebra
  have : FiniteDimensional K M := hi
  let e := algebraMap L (AlgebraicClosure L)
  let := (e.comp f).toAlgebra
  let u : ι → (M →ₐ[K] AlgebraicClosure L) := fun a =>
    { e.comp (j a) with commutes' := fun y => congrArg e (DFunLike.congr_fun (he a) y) }
  have hb : Bijective u := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun a b h => hj (RingHom.ext fun y => e.injective (DFunLike.congr_fun h y)), ?_⟩
    exact hc.trans (AlgHom.card K M (AlgebraicClosure L)).symm
  apply e.injective
  rw [map_prod]
  refine (Algebra.norm_eq_prod_embeddings K (AlgebraicClosure L) x).trans ?_
  exact (Fintype.prod_bijective u hb _ _ (fun _ => rfl)).symm

theorem normUnits_emb {i : K →+* M} (hi : i.Finite)
    {ι : Type*} [Fintype ι] (j : ι → (M →+* L)) (hj : Injective j)
    (he : ∀ a, (j a).comp i = f) (hc : Fintype.card ι = i.degree) (x : Mˣ) :
    Units.map f.toMonoidHom (i.normUnits x) =
      ∏ a, Units.map (j a).toMonoidHom x :=
  Units.ext ((algebraNorm_emb f hi j hj he hc x).trans (map_prod (Units.coeHom L)
    (fun a => Units.map (j a).toMonoidHom x) _).symm)

end OAI.NumberTheory.Langlands.RingHom
