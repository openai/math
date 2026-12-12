module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.FG

/-! # Cutting equations of a closed subscheme

Convenience wrappers for local normal coordinates.
-/

@[expose] public section
open CategoryTheory Topology

namespace AlgebraicGeometry.Scheme
namespace IdealSheafData

universe u

variable {X Y Z T : Scheme.{u}} {ι : Type*}

/-- The sections z generating I in every stalk on V. -/
structure CutsOn (I : X.IdealSheafData) (z : ι → X.Raw) (V : Set X) : Prop where
  reg (m : ι) : X.RegOn V (z m)
  cuts (x : X) (hx : x ∈ V) : I.stalk x = Ideal.span (Set.range fun m => z m x)

variable {I : X.IdealSheafData} {z : ι → X.Raw} {V : Set X}

lemma CutsOn.mono (h : I.CutsOn z V) {W : Set X} (hW : W ⊆ V) :
    I.CutsOn z W :=
  ⟨fun m x hx => h.reg m x (hW hx), fun x hx => h.cuts x (hW hx)⟩

lemma CutsOn.comap (h : I.CutsOn z V) (f : Y ⟶ X) :
    (I.comap f).CutsOn (f.rawMap ∘ z) (f ⁻¹' V) where
  reg m := (h.reg m).map f
  cuts x hx := by
    rw [stalk_comap, h.cuts _ hx, Ideal.map_span, ← Set.range_comp]
    rfl

lemma ker_of_closed_pullback {i : Z ⟶ X} [IsClosedImmersion i]
    {j : T ⟶ Y} {f : Y ⟶ X} {g : T ⟶ Z} (sq : IsPullback j g f i) :
    j.ker = i.ker.comap f := by
  rw [← sq.isoPullback_hom_fst, Hom.ker_comp_of_isIso, ker_fst_of_isClosedImmersion]

lemma CutsOn.pullback {i : Z ⟶ X} [IsClosedImmersion i] (h : i.ker.CutsOn z V)
    {j : T ⟶ Y} {f : Y ⟶ X} {g : T ⟶ Z} (sq : IsPullback j g f i) :
    j.ker.CutsOn (f.rawMap ∘ z) (f ⁻¹' V) := by
  rw [ker_of_closed_pullback sq]
  exact h.comap f

lemma CutsOn.le_ker (h : I.CutsOn z V) (g : Y ⟶ X) (hg : ∀ y, g y ∈ V) :
    I ≤ g.ker ↔ ∀ y m, g.mapOs y (z m (g y)) = 0 := by
  rw [g.le_ker_iff_stalk]
  refine forall_congr' fun y => ?_
  rw [h.cuts _ (hg y), Ideal.span_le, Set.range_subset_iff]
  rfl

lemma CutsOn.le_ker_iff_appTop (h : I.CutsOn z Set.univ) (g : Y ⟶ X) :
    I ≤ g.ker ↔ ∀ m, g.appTop ((h.reg m).sectionOf (U := ⊤)) = 0 := by
  let s (m) : Γ(X, ⊤) := (h.reg m).sectionOf (U := ⊤)
  have h' y m : g.mapOs y (z m (g y)) = Y.germOs ⊤ y trivial (g.appTop (s m)) := by
    erw [← (h.reg m).germOs_sectionOf (U := ⊤) _ trivial, Hom.mapOs_germOs]
    rfl
  change _ ↔ ∀ m, g.appTop (s m) = 0
  rw [h.le_ker g (by simp)]
  simp_rw [h']
  exact ⟨fun e m => Y.germOs_ext fun y _ => (e y m).trans (map_zero _).symm,
    fun e y m => by rw [e m, map_zero]⟩

lemma exists_cutsOn {x : X} [Finite ι] (t : ι → X.Os x)
    (fg : FGAt x I.stalk) (h : I.stalk x = Ideal.span (Set.range t)) :
    ∃ (z : ι → X.Raw) (U : X.Opens), x ∈ U ∧ (∀ m, z m x = t m) ∧ I.CutsOn z U := by
  choose z hz hz' using fun m => X.exists_regAt (t m)
  obtain ⟨U, hx, hU⟩ := exists_affine_nhds
    ((Filter.eventually_all.mpr fun m => (hz m).eventually).and
      (fg.eventually_eq (fgAt_span hz) (by rwa [show (fun m => z m x) = t from funext hz'])))
  exact ⟨z, U, hx, hz', fun m y hy => (hU y hy).1 m, fun y hy => (hU y hy).2⟩

end IdealSheafData
end AlgebraicGeometry.Scheme
