module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Layout
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Carries

/-!
# Obtaining and reading a box layout
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B V : Type} [CommRing A] [CommRing B] [CommRing V] [Algebra A V]
  {z : A} {π : A →+* B} {t : Vˣ}

private lemma inverse {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module B M] [Module B N]
    (e : M ≃ₗ[B] N) (U : Submodule B N) :
    spanMap e.toLinearMap (spanMap e.symm.toLinearMap U) = U := by
  have : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    ext; exact e.apply_symm_apply _
  rw [←spanMap_comp, this, spanMap_id]

lemma seats {h : Inverts z (Fin n → V)} (H : Leg z π)
    (inj : Function.Injective (algebraMap A V)) (U : P.BoxView A V)
    (main : Follows z π U.1) (r : a.Returns h U.1)
    (zero : U.1 0 = fun _ => shore A V n)
    (aux : ∀ i, IsModification z π 1 (shore A V _) (U.2 i)) :
    ∃ u : P.Cast a B, Layout inj π h U u := by
  obtain ⟨F, hF⟩ := r.exists_assemble H main zero
  let u : P.Cast a B :=
    (fun b => FlagPoint.map (IsBC.equiv (proscenium inj π _).symm) (F b),
     fun i => QuotientPoint.map (IsBC.equiv (proscenium inj π _).symm) (aux i).point)
  refine ⟨u, ?_, ?_⟩
  · have : Cast.block inj π u = F :=
      funext fun b => FlagPoint.ext (funext fun v => inverse _ _)
    rw [this, ←hF]
    apply assembled
  · intro i
    have : Cast.aux inj π u i = (aux i).point := QuotientPoint.ext (inverse _ _)
    rw [this, (aux i).modify_point H]

private lemma in_span {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module B M] [Module B N]
    (e : M ≃ₗ[B] N) (U : Submodule B M) (x : M) :
    e x ∈ spanMap e.toLinearMap U ↔ x ∈ U := by
  refine ⟨fun h => ?_, fun h => mem_spanMap (f := e.toLinearMap) h⟩
  rw [spanMap_eq_map] at h
  obtain ⟨y, hy, he⟩ := h
  rwa [←e.injective he]

open Auditorium
lemma seats_layer {U : Submodule A (Fin n → V)} {d : Matrix (Fin n) (Fin n) B}
    (H : Leg z π) (inj : Function.Injective (algebraMap A V)) (c : Carries π U d)
    {r : ℕ} (q : QuotientPoint B (Fin n → B) r)
    (h : U = modify (QuotientPoint.map (IsBC.equiv (proscenium inj π n)) q)) :
    q.kernel = (Matrix.toLin' d).range := by
  have key (u : Fin n → A) : Columns.build A (1 : Mat n V) u ∈ U ↔ π ∘ u ∈ q.kernel := by
    rw [h, ←Columns.coords_symm inj rfl, mem_modify, ←proscenium_row]
    exact in_span _ _ (row π u)
  ext y
  rw [c]
  constructor
  · intro hy
    choose u hu using fun i => H.surjective (y i)
    have he : π ∘ u = y := funext hu
    exact ⟨u, (key u).mpr (he.symm ▸ hy), he⟩
  · rintro ⟨u, hu, rfl⟩
    exact (key u).mp hu

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
