module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.LatTest
public import OAI.NumberTheory.Langlands.LatticeModifications.EdgeMap
public import OAI.NumberTheory.Langlands.AG.Power
public import OAI.NumberTheory.Langlands.LatticeModifications.ChainOps

/-! # Relabelling and Frobenius morphisms -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {u v w : List (Step n E)} {X : Space k}

namespace lat

lemma frob_naturality (d : ℤ) {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (L : Lat p n A) :
    ((L.map φ.hom.toRingHom).map (pfrobPow B p d)).pt =
      (lat p k n).map φ (L.map (pfrobPow A p d)).pt := by
  rw [← Lat.pt_map, ← Lat.map_comp, ← Lat.map_comp]
  congr 2
  exact RingHom.ext fun _ => (map_pfrobPow p d φ.hom.toRingHom _).symm

variable (p k n) in
/-- Frobenius iterate. -/
def frob (d : ℤ) : lat p k n ⟶ lat p k n :=
  (Lat.onPerfect p k n).lift
    (fun {A} _ L => Lat.pt (Lat.map (pfrobPow A p d) L)) (frob_naturality d)

@[simp]
lemma frob_pt (d : ℤ) [PerfectRing A p] (L : Lat p n A) :
    (frob p k n d).app L.pt = (L.map (pfrobPow A p d)).pt := by
  erw [frob, Lat.pt, OnPerfect.lift_point]

lemma Down.frob {x y : lat p k n A} {r} (h : Down r x y) (d : ℤ) :
    Down r ((lat.frob p k n d).app x) ((lat.frob p k n d).app y) :=
  mapsDown _ _ (fun A _ L M h => by rw [frob_pt, frob_pt]; exact (h.map _).pt) h

lemma shrinkHom_frob (d : ℤ) : ShrinkHom ((frob p k n d).app (A := A)) := by
  apply shrink_hom
  intro A _
  simp only [frob_pt]
  exact ⟨fun _ _ h => Lat.shrinkHom_pt.mono (Lat.map_mono _ h), fun _ _ => by
    rw [Lat.map_shrink, Lat.shrinkHom_pt.shrink]⟩

@[simp] lemma frob_zero : frob p k n 0 = 𝟙 _ :=
  hom_ext fun _ _ _ => by simp

lemma frob_add (d d' : ℤ) : frob p k n (d+d') = frob p k n d' ≫ frob p k n d :=
  hom_ext fun _ _ _ => by rw [comp_app, frob_pt, frob_pt, frob_pt, pfrobPow_add, Lat.map_comp]

@[simp] lemma frob_std (d : ℤ) :
    (frob p k n d).app (std p n A) = std p n A := by
  rw [← map_std (core.proj p A), ← Lat.pt_std, Hom.naturality, frob_pt, Lat.map_std]

instance (d : ℤ) : IsIso (frob p k n d) :=
  ⟨frob p k n (-d), by simp [← frob_add], by simp [← frob_add]⟩

end lat

variable {E' E'' : Type}

namespace latSpace

variable (p k n) in
/-- Frobenius and simultaneous renaming of factors. -/
def F (d : ℤ) (σ : E ≃ E') : latSpace p k n E ⟶ latSpace p k n E' where
  app x i := (lat.frob p k n d).app (x (σ.symm i))
  naturality φ x := funext fun _ => (lat.frob p k n d).naturality φ (x _)

variable (d : ℤ) (σ : E ≃ E')

@[simp] lemma F_app_apply (x : latSpace p k n E A) (i : E') :
    (F p k n d σ).app x i = (lat.frob p k n d).app (x (σ.symm i)) := rfl

lemma shrinkHom_F : ShrinkHom ((F p k n d σ).app (A := A)) :=
  ⟨fun _ _ h _ => (lat.shrinkHom_frob d).mono (h _),
    fun i x => funext fun _ => (lat.shrinkHom_frob d).shrink i (x _)⟩

lemma Edge.F {s : Step n E} {x y : latSpace p k n E A} (h : Edge s x y) :
    Edge (s.map σ) ((F p k n d σ).app x) ((F p k n d σ).app y) :=
  (h.reindex σ).map _ (fun _ _ _ _ h => h.frob _)

@[simp] lemma F_std :
    (F p k n d σ).app (std p n E A) = std p n E' A :=
  funext fun _ => lat.frob_std _

lemma F_trans (d' : ℤ) (τ : E' ≃ E'') :
    F p k n (d' + d) (σ.trans τ) = F p k n d σ ≫ F p k n d' τ := by
  refine Space.hom_ext fun _ _ => funext fun i => ?_
  simp [lat.frob_add]

@[simp] lemma F_refl : F p k n 0 (Equiv.refl E) = 𝟙 _ := by
  refine Space.hom_ext fun _ _ => funext fun i => ?_
  simp

@[reassoc (attr := simp)] lemma F_symm : F p k n d σ ≫ F p k n (-d) σ.symm = 𝟙 _ := by
  simp [← F_trans]

@[reassoc (attr := simp)] lemma symm_F : F p k n (-d) σ.symm ≫ F p k n d σ = 𝟙 _ := by
  simp [← F_trans]

instance : IsIso (F p k n d σ) := ⟨_, F_symm .., symm_F ..⟩

end latSpace

namespace chain

variable (p k) in
/-- Apply Frobenius and rename factors on a chain. -/
def F (d : ℤ) (σ : E ≃ E') (w : List (Step n E)) :
    chain p k w ⟶ chain p k (w.map (Step.map σ)) where
  app x := x.relabel (Step.map σ) (latSpace.F p k n d σ).app
    (fun _ _ _ h => latSpace.Edge.F d σ h)
  naturality φ x := Path.ext fun i => (latSpace.F p k n d σ).naturality φ (x.v i)

variable (d : ℤ) (σ : E ≃ E')

@[reassoc (attr := simp)] lemma F_src :
    F p k d σ w ≫ src p k _ = src p k _ ≫ latSpace.F p k n d σ := rfl

@[reassoc (attr := simp)] lemma F_tgt :
    F p k d σ w ≫ tgt p k _ = tgt p k _ ≫ latSpace.F p k n d σ := rfl

@[reassoc] lemma F_vertex (i : ℕ) :
    F p k d σ w ≫ vertex p k _ i = vertex p k _ i ≫ latSpace.F p k n d σ := rfl

@[simp] lemma F_app_src (x : chain p k w A) :
    ((F p k d σ w).app x).src = (latSpace.F p k n d σ).app x.src := rfl

@[simp] lemma F_app_tgt (x : chain p k w A) :
    ((F p k d σ w).app x).tgt = (latSpace.F p k n d σ).app x.tgt := rfl

@[simp] lemma F_app_v (x : chain p k w A) (i : ℕ) :
    ((F p k d σ w).app x).v i = (latSpace.F p k n d σ).app (x.v i) := rfl

lemma map_symm (w : List (Step n E)) :
    (w.map (Step.map σ)).map (Step.map σ.symm) = w := by
  have h : (Step.map σ.symm ∘ Step.map σ : Step n E → _) = id := by
    ext; all_goals simp
  simp [h]

instance : IsIso (F p k d σ w) := by
  refine ⟨F p k (-d) σ.symm _ ≫ cast p k (map_symm σ w),
    hom_ext fun i => ?_, hom_ext fun i => ?_⟩
  · simp only [Category.assoc, cast_vertex, F_vertex, F_vertex_assoc,
      latSpace.F_symm, Category.comp_id, Category.id_comp]
  · simp only [Category.assoc, F_vertex, cast_vertex_assoc, F_vertex_assoc,
      latSpace.symm_F, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in
lemma append_F (f : X ⟶ chain p k u) (g : X ⟶ chain p k v)
    (h : f ≫ tgt p k _ = g ≫ src p k _) :
    append f g h ≫ F p k d σ _ ≫ cast p k List.map_append =
      append (f ≫ F p k d σ _) (g ≫ F p k d σ _) (by
        rw [Category.assoc, Category.assoc, F_tgt, F_src, ← Category.assoc,
          h, Category.assoc]) := by
  refine Space.hom_ext fun _ x => ext fun i => ?_
  simp only [comp_app, cast_app, Path.cast_v, append_app, F_app_v, Path.append_v,
    List.length_map]
  split <;> rfl

end chain
end OAI.NumberTheory.Langlands.LatticeModifications
