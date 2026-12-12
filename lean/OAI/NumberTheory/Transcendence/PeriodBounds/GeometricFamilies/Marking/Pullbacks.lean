module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Fibers
public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Along.Ops
import OAI.NumberTheory.Transcendence.Geo.Blowup.SNC
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.PD.Equations

/-!
# Pullback stability

Compactifications, compatibility and allowable sources under base change,
including the Cartier property of a smooth divisor.

Uses and adapts earlier work throughout. Compatibility adapts inline
the `insideIso` from OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Calibration (`LogRecipe`).
Singleton argument uses Geo.Blowup.SNC on the identity blowup.
-/

public section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

variable {A B : Type} [CommRing A] [CommRing B]
  {X : Cell (SchFT A)} {Y : Cell (SchFT B)}

lemma Compatible.pull (h : Compatible X)
    {u : Sp B ⟶ Sp A} {f : Cell.Along Y X u} (hf : f.IsCart) : Compatible Y := by
  obtain ⟨D, ⟨e⟩⟩ := h
  have : IsIso f.hom := hf
  refine ⟨D.map (SnPair.baseChangeFunctor u), ⟨?_⟩⟩
  exact (D.mapCompIso (SnPair.baseChangeFunctor u) (SnPair.openF _)).symm ≪≫
    D.mapCompIso (SnPair.openF _) (SFT.baseChangeFunctor u) ≪≫
    Cell.mapIso (SFT.baseChangeFunctor u) e ≪≫
    (asIso f.hom).symm

open Scheme.IdealSheafData in
lemma snc_divisor {S : Scheme.{0}} {Z D : SFT S} [Smooth Z.π] [Smooth D.π]
    {j : D ⟶ Z} [IsClosedImmersion j.hom] (h : j.hom.ker.IsCartier) :
    Z.π.SNC (fun _ : Unit ↦ j.hom.ker) := by
  have h' : Z.π.SmoothIdeal j.hom.ker :=
    Scheme.Hom.smoothIdeal_ker_iff.mpr ⟨by rw [j.over]; infer_instance, fun _ => Z.π.smoothAt _⟩
  simpa only [Category.id_comp, comap_id] using (IsBlowup.id h).snc_singleton h' Unit

open Scheme.IdealSheafData in
lemma pull_divisor {S T : Scheme.{0}} {Z D : SFT S} [Smooth Z.π] [Smooth D.π]
    {j : D ⟶ Z} [hcl : IsClosedImmersion j.hom] (h : j.hom.ker.IsCartier)
    (u : T ⟶ S) {Z' D' : SFT T} {j' : D' ⟶ Z'}
    {d : SFT.Cart u D' D} {z : SFT.Cart u Z' Z} (hj : d.Comm z j' j) :
    IsClosedImmersion j'.hom ∧ j'.hom.ker.IsCartier := by
  refine ⟨MorphismProperty.of_isPullback hj.pb hcl, ?_⟩
  rw [ker_of_closed_pullback hj.pb.flip]
  exact ((snc_divisor h).baseChange z.pb).isCartier ()

lemma Source.single (Z : SNC A) : Source (.single Z.U) :=
  .inl ⟨Z, rfl⟩

lemma Source.pair {Z D : SNC A} (j : D ⟶ Z) [IsClosedImmersion j.U.hom]
    (h : j.U.hom.ker.IsCartier) : Source (.pair j.U) :=
  .inr ⟨Z, D, j, inferInstance, h, rfl⟩

lemma Source.single_baseChange (Z : SNC A) (u : Sp B ⟶ Sp A) :
    Source (.single (Z.U.baseChange u)) :=
  .single (Z.baseChange u)

lemma Source.pair_baseChange {Z D : SNC A} (j : D ⟶ Z) [IsClosedImmersion j.U.hom]
    (h : j.U.hom.ker.IsCartier) (u : Sp B ⟶ Sp A) :
    Source (.pair (j.U.baseChange u)) := by
  obtain ⟨hj, hc⟩ := pull_divisor h u (SFT.comm_baseChange j.U u)
  exact .inr ⟨_, _, j.baseChange u, hj, hc, rfl⟩

lemma Source.exists_pull (h : Source X) (u : Sp B ⟶ Sp A) :
    ∃ (Y : Cell (SchFT B)) (f : Cell.Along Y X u), Source Y ∧ f.IsCart := by
  obtain ⟨Z, rfl⟩ | ⟨Z,D,j,hj,hc,rfl⟩ := h
  · exact ⟨_, _, .single_baseChange Z u, Cell.Along.isCart_singleCart (Z.U.cart u)⟩
  · exact ⟨_, _, .pair_baseChange j hc u,
      Cell.Along.isCart_pairCart (SFT.comm_baseChange j.U u)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
