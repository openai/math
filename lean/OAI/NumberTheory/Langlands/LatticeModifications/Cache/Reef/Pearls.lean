module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Flint
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.DG.Pre
import OAI.NumberTheory.Langlands.DG.Shape.TensorUnitDiag

/-!
# Coupon rank lemma and unit point packing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open DG _root_.CategoryTheory

set_option autoImplicit false


open DG.Shape.one in
theorem dockLaw : DockLaw :=
  ⟨⟨⟨DG.Shape.one, v, fun _ => rfl, constant, projection_constant⟩⟩⟩

-- Adapted from ArithmeticShtukas.Mountain.Salon to avoid the import.
private lemma vertex_change {C D : DGCat.{0}} {x y : C.Obj} (i : x ≅ y) :
    Nonempty ((vert D (K := C.bar) x).enh ≅ (vert D (K := C.bar) y).enh) := by
  let v : Enh C ((C ⇉ D) ⇉ D) := (swapDiag ..).obj (Strict.id (C ⇉ D)).enh
  have f (x : C.Obj) : v.ob x = (vert D (K := C.bar) x).enh := by
    rw [← vert_obj]
    unfold v
    rw [← Strict.comp_obj, vert_swap, ← Strict.enh_comp, ← Strict.comp_enh,
        Strict.comp_id]
  rw [← f, ← f]
  exact ⟨v.h.mapIso i⟩

variable {M α β : Type} {U : Test α} {V : Test β} {X Y : DGCat.{0}}

/-- Coupons along S are isomorphic on equal-label, equal-rank tickets. -/
private lemma SAt_iso (k : Rack M X Y U V) (h : U.Ranked) {a b : U.Packet}
    (l : U.label a = U.label b) (r : U.rank a = U.rank b) :
    Nonempty (k.SAt a ≅ k.SAt b) :=
  (vertex_change (h.iso l r).some).map k.S.postChange


theorem pebbleLaw [ZenithLaw] : PebbleLaw where
  s_iso v t _ _ _ _ ha hb :=
    SAt_iso t.rack
      (ZenithLaw.polished v.gx.choose_spec).rich.toRanked
      (ha.2.trans hb.2.symm) (ha.1.trans hb.1.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
