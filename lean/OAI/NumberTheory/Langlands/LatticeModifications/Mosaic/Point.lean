module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.TileBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-!
# Perfect points on the tile
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG Space

variable {n : ℕ} {E : Type} {w : List (Step n E)}
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {A B : CommAlgCat.{0} k} {a : Mosaic w}

lemma hits_local (x : chain p k w A)
    (h : ZLocal A fun φ => a.Hits ((chain p k w).map φ x)) : a.Hits x := by
  intro e v hv
  refine LocEq.eq (h.mono fun φ h => ?_)
  rw [(lat.shrinkHom_map φ).shrink]
  exact h e v hv

instance : ZariskiSep (a.tiles p k).space :=
  ⟨fun h => Subtype.ext (LocEq.eq (h.mono fun _ e => congrArg Subtype.val e))⟩

instance : Zariski (a.tiles p k).space := by
  apply Zariski.mk'
  intro A S hs f
  obtain ⟨x,h⟩ := Zariski.exists_glue S hs (f ≫ a.tileChain p k)
  refine ⟨⟨x, hits_local x ?_⟩,fun _ φ he => Subtype.ext (h φ he)⟩
  exact hs.mono fun φ he => by rw [h φ he]; exact (f.app ⟨_,he⟩).2

instance [Finite E] : PerfectLocal p (a.tiles p k).space := by
  apply Subsp.perfectLocal
  intro A x hx
  apply ZLocal.mono (ZLocal.all fun e : E => ZLocal.all fun v : {v // a.Boundary e v} =>
    PerfectLocal.back_eq (X := lat p k n) p (A := A)
      (x := x.v v.val.val e)
      (y := shrinkBy (exponent w e v.val) (x.src e))
      (by rw [(lat.shrinkHom_map _).shrink]; exact hx e v.val v.2))
  intro _ φ h e v hv
  specialize h e ⟨v,hv⟩
  rw [(lat.shrinkHom_map _).shrink] at h
  exact h

instance [Finite E] : IsPerfect p (a.tiles p k).space := PerfectLocal.isPerfect p

variable [PerfectRing A p]

lemma hits_pt (x : Chain p w A) :
    a.Hits x.pt ↔ a.Centered x := by
  constructor
  · intro h
    apply Boundaries.returns (L := x.src.sub)
    intro e v hv
    rw [show x.src.sub e = (x.src e).sub from rfl, Lat.shift_sub]
    change ((x.v v.val) e).sub = _
    apply congrArg Lat.sub
    apply Lat.pt_injective
    rw [Lat.shrinkHom_pt.shrink]
    exact h e v hv
  · intro h e v hv
    have hh := h.boundaries x.follows x.placements_zero e v hv
    rw [show x.src.sub e = (x.src e).sub from rfl, Lat.shift_sub] at hh
    change ((x.v v.val) e).pt = shrinkBy _ (x.src e).pt
    rw [← Lat.shrinkHom_pt.shrink]
    exact congrArg Lat.pt (Lat.sub_injective hh)

variable {L : Lats p n E A}

/-- Flags map to tiles. -/
def LFlags.tile (F : a.LFlags L) : a.tile p k A :=
  ⟨(toChain F).pt, (hits_pt _).mpr (centered_toChain _)⟩

lemma LFlags.tile_base (F : a.LFlags L) :
    (a.tileBase p k).app F.tile = L.pt :=
  congrArg Lats.pt (src_toChain _)

lemma LFlags.tile_injective : Function.Injective (LFlags.tile (a := a) (L := L)) := by
  intro F G e
  exact toChain_injective (Chain.pt_bijective.1 (congrArg Subtype.val e))

lemma exists_flags (x : a.tile p k A) (hx : (a.tileBase p k).app x = L.pt) :
    ∃ F : a.LFlags L, F.tile = x := by
  obtain ⟨x,hx'⟩ := x
  obtain ⟨y,rfl⟩ := Chain.pt_bijective.2 x
  obtain ⟨F,hF⟩ := ((hits_pt _).mp hx').exists_flags (Lats.pt_bijective.1 hx)
  exact ⟨F,Subtype.ext (congrArg Chain.pt hF)⟩

lemma LFlags.tile_map [PerfectRing B p] (F : a.LFlags L) (φ : A ⟶ B) :
    (a.tile p k).map φ F.tile = (F.baseChange φ.hom.toRingHom).tile := by
  apply Subtype.ext
  change (chain p k w).map φ (toChain F).pt = (toChain (F.baseChange _)).pt
  rw [← baseChange_toChain]
  exact (Chain.pt_baseChange φ _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
