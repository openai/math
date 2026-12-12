module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeCoh
public import OAI.NumberTheory.Transcendence.Lefschetz.Local
import OAI.NumberTheory.Transcendence.Lefschetz.SpaceCart

/-! # Cubes of spaces with locally split legs -/

public section
open CategoryTheory Topology

namespace OAI.NumberTheory.Transcendence.Cube
open Betti SpaceOver

variable {ι : Type} (X : Cube ι ⥤ TopCat.{0})

/-- View the spaces over the center. -/
private def over : Cube ι ⥤ SpaceOver (X.obj empty) where
  obj a := ⟨X.obj a, (X.map (stop a)).hom⟩
  map {_ b} f := ⟨(X.map f).hom, ConcreteCategory.congr_hom (X.map_comp f (stop b)).symm⟩
  map_id _ := Hom.ext (congrArg TopCat.Hom.hom (X.map_id _))
  map_comp f g := Hom.ext (congrArg TopCat.Hom.hom (X.map_comp f g))

private def restrict (u : Set (X.obj empty)) : over X ⋙ onSet u ⟶ X :=
  Functor.whiskerLeft (over X) (onSetVal u)

private lemma restrict_equifibered (u) : NatTrans.Equifibered (restrict X u) :=
  fun _ _ f ↦ TopCart.isPullback (topCart_onSet_map ((over X).map f) u)

private lemma restrict_split (i : ι) {u v : Set (X.obj empty)}
    (h : v ⊆ u) (s : C(u, X.obj (one i))) (hs : ∀ y, leg X i (s y) = y.val) :
    IsSplitEpi (leg (over X ⋙ onSet v) i) := by
  let p := ((over X).obj empty).onSetπ v
  refine split_pull (restrict_equifibered X v (stop (one i)))
    (TopCat.ofHom (s.comp (⟨_,continuous_inclusion h⟩ : C(v,u)) |>.comp p)) ?_
  refine TopCat.ext (fun y ↦ (hs _).trans ?_)
  exact ConcreteCategory.congr_hom (X.map_id empty) y.val

variable [LinearOrder ι] [Fintype ι]
variable (A : Type) [AddCommGroup A]

/-- For any diagram the negative-degree vertex groups vanish. -/
lemma low_via {D : Type*} [Category* D] (F : D ⥤ TopCat.{0}) (d : D)
    (n : ℤ) (hn : n < 0) : Subsingleton (((via F A).obj (Opposite.op d)).H n) := by
  have : Subsingleton (((via F A).obj (Opposite.op d)).E n) := Betti.isGE n hn
  infer_instance

lemma vanish_top [Cell.LocalVanishing.{0,0}] (hx : IsCartesian X)
    (hs : ∀ i (b : X.obj empty), ∃ u : Set (X.obj empty),
      b ∈ u ∧ IsOpen u ∧ ∃ s : C(u, X.obj (one i)), ∀ y, leg X i (s y) = y.val)
    (n : ℤ) (hn : n < Fintype.card ι) :
    Subsingleton ((baseCell ι).HS X A n) := by
  refine Cell.LocalVanishing.vanish (baseCell ι) (over X) A n ?_
  intro b
  choose u ub uo s hs using fun i ↦ hs i b
  have h (v) (hv : v ⊆ ⋂ i, u i) (m : ℤ) (hm : m ≤ n) :
      Subsingleton ((baseCell ι).HS (over X ⋙ onSet v) A m) := by
    refine (vanish_cell_iff (via (𝟭 _) A) (over X ⋙ onSet v) m).mp ?_
    exact vanish_split _ (hx.of_equifibered (restrict_equifibered X v))
      (fun i ↦ restrict_split X i (hv.trans (Set.iInter_subset u i)) _ (hs i))
      0 (fun a ↦ low_via A _ _) m (by omega)
  exact ⟨_,Set.mem_iInter.mpr ub,isOpen_iInter_of_finite uo,h _ le_rfl _ le_rfl,
    fun _ e _ ↦ h _ e _ (by omega)⟩

end OAI.NumberTheory.Transcendence.Cube
