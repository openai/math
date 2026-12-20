/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Rack

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Hom

open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {X Y Z : C.Obj}
  (a a' : Y ⟶ₕ Z) (b b' : X ⟶ₕ Y)

theorem sub_comp : (a - a').comp b = a.comp b - a'.comp b := by ext; simp
theorem comp_sub : a.comp (b - b') = a.comp b - a.comp b' := by ext; simp
theorem zero_comp : (0 : Y ⟶ₕ Z).comp b = 0 := by ext; simp
theorem comp_zero : a.comp (0 : X ⟶ₕ Y) = 0 := by ext; simp

end OAI.NumberTheory.RankCircuits.HX.Hom

namespace OAI.NumberTheory.RankCircuits.Arena.Obj

open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}
  (V : (C.views g).Obj)
  {I : NSA.Obj.{0}} [G.Small I] [g.Small I]

abbrev Edge := V.carrier ⟶ₕ V.carrier

def blocks (A : I → I → V.Edge) : (V.rack I).Edge :=
  Hom.copi (A := fun _ => V.carrier) (fun i =>
    Hom.pi (A := fun _ => V.carrier) (A i))

/-- Block from i to j. -/
def tile (f : (V.rack I).Edge) (i j : I) : V.Edge :=
  (V.pick j).comp (f.comp (V.post i))

@[legal] theorem legal_blocks : Legal (@blocks G g κ C) := by unfold blocks; legal
@[legal] theorem legal_tile : Legal (@tile G g κ C) := by unfold tile; legal

theorem tile_blocks {A : I → I → V.Edge} (i j : I) (l : Legal A := by legal) :
    V.tile (V.blocks A) i j = A i j := by
  simp (disch := licit) [tile, blocks, post, pick]

theorem tile_ext {f h : (V.rack I).Edge} (d : ∀ i j, V.tile f i j = V.tile h i j) :
    f = h :=
  Hom.pi_left_ext (fun i => Hom.pi_ext (fun j => d i j))

variable (f h : (V.rack I).Edge) (i j : I)

theorem tile_add : V.tile (f + h) i j = V.tile f i j + V.tile h i j := by
  unfold tile; ext; simp

theorem tile_sub : V.tile (f - h) i j = V.tile f i j - V.tile h i j := by
  unfold tile; rw [Hom.sub_comp, Hom.comp_sub]

theorem tile_comp :
    V.tile (f.comp h) i j = ∑ₕ k, (V.tile f k j).comp (V.tile h i k) := by
  unfold tile
  rw [Hom.comp_assoc, ← Hom.comp_assoc (V.pick j),
    ← Hom.comp_id ((V.pick j).comp f), ← V.patchwork I,
    Hom.comp_sum, Hom.sum_comp]
  exact Hom.sum_congr (fun _ => by simp only [Hom.comp_assoc])

theorem entry_tiles {p q : (V.rack I).Pt} {x y : I → V.Pt}
    (hp : p.Packed x) (hq : q.Packed y) :
    p.Entry f q ↔ ∀ a b, (x a).Entry (V.tile f a b) (y b) := by
  rw [hp.from_bank]
  exact forall_congr' (fun _ => hq.to_bank rfl)

end OAI.NumberTheory.RankCircuits.Arena.Obj
