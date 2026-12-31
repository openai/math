module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicNormalize
public import OAI.NumberTheory.Langlands.LatticeModifications.PolygonPath

/-! # Assembling flag polygons -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open scoped Pointwise

variable {R B V : Type} [CommRing R] [CommRing B] [AddCommGroup V] [Module R V]
variable {n : ℕ} {E : Type} {w : List (Step n E)}
variable {z : R} {π : R →+* B}

/-- Flag in the residue of the initial lattice for each block. -/
abbrev Flags (a : Mosaic w) (π : R →+* B) (L : E → Submodule R V) :=
  ∀ b : a.Block, FlagPoint B (Change π (L b.val.factor)) b.val.wt

variable {a : Mosaic w} {L : E → Submodule R V} {X : Placements w (Submodule R V)}

structure Assembled (h : Inverts z V) (F : a.Flags π L)
    (X : Placements w (Submodule R V)) : Prop where
  boundary : a.Boundaries h L X
  block (b : a.Block) : b.val.normPath h X = flagPath (F b)

variable (H : Leg z π) (h : Inverts z V)

include H in
lemma exists_assemble (F : a.Flags π L) :
    ∃ X, Assembled h F X := by
  obtain ⟨p, hp, hb⟩ := a.exists_paste
    (fun e v => h.shift (exponent w e v) (L e))
    (fun b hb v => h.shift (b.power v) (flagPath (F ⟨b,hb⟩) v))
    (fun b _ => by rw [flagPath_zero, b.power_zero])
    (fun b hb => by
      rw [flagPath_last _ H, ← h.shift_one, ← h.shift_add, b.power_last a hb, sub_add_cancel])
  refine ⟨fun v e => p e v, hp, fun b => funext fun v => ?_⟩
  rw [Polygon.normPath, hb _ b.property, h.shift_neg_shift]

def assemble (H : Leg z π) (h : Inverts z V) (F : a.Flags π L) :=
  (exists_assemble H h F).choose

lemma assembled (F : a.Flags π L) : Assembled h F (assemble H h F) :=
  (exists_assemble H h F).choose_spec

variable {F : a.Flags π L} {h : Inverts z V}

namespace Assembled

lemma vertex (hx : Assembled h F X) (b : a.Block) (v : b.val.Vertex) :
    X (b.val.vertex v) b.val.factor =
      h.shift (b.val.power v) (flagPath (F b) v) := by
  rw [← hx.block, Polygon.shift_normPath]

lemma unique (hx : Assembled h F X) {Y} (hy : Assembled h F Y) : X = Y := by
  funext v e
  refine vertex_cases a (P := fun e v => X v e = Y v e) ?_ ?_ e v
  · intro e v hv
    rw [hx.boundary _ _ hv, hy.boundary _ _ hv]
  · intro b hb v
    exact (hx.vertex ⟨b,hb⟩ v).trans (hy.vertex ⟨b,hb⟩ v).symm

lemma eq_assemble (hx : Assembled h F X) : X = assemble H h F :=
  hx.unique (assembled ..)

include H

lemma follows (hx : Assembled h F X) (hr : Ranks X) : Follows z π X := by
  refine hx.boundary.follows H hr (fun b hb => ?_)
  change DownPath z π b.wt ((⟨b,hb⟩ : a.Block).val.normPath h X)
  rw [hx.block]
  exact downPath_flag _ H

lemma vertices (hx : Assembled h F X) {P : E → Submodule R V → Prop}
    (hl : ∀ e, P e (L e))
    (hs : ∀ e i M, P e M → P e (h.shift i M))
    (hm : ∀ e r M, IsModification z π r (L e) M → P e M)
    (v e) : P e (X v e) := by
  refine a.vertex_cases (P := fun e v => P e (X v e)) ?_ ?_ e v
  · intro e v hv
    rw [hx.boundary _ _ hv]
    exact hs _ _ _ (hl e)
  · intro b hb v
    have he : X (b.vertex v) b.factor = _ := hx.vertex ⟨b,hb⟩ v
    rw [he]
    exact hs _ _ _ (hm _ _ _ (isModification_modify _ H))

end Assembled

lemma assemble_injective (h : Inverts z V) :
    Function.Injective (assemble H h (a := a) (L := L)) := by
  intro F G e
  funext b
  apply flagPath_injective H
  rw [← (assembled H h F).block b, ← (assembled H h G).block b, e]

lemma Returns.exists_assemble (hx : a.Returns h X) (f : Follows z π X) (hz : X 0 = L) :
    ∃ F : a.Flags π L, assemble H h F = X := by
  have hb := hx.boundaries f hz
  choose F hF using fun (b : a.Block) =>
    (f.normPath H h b.val).exists_flag H (hb.norm_zero b.property) (hb.norm_last b.property)
  have ha : Assembled h F X := ⟨hb, fun b => (hF b).symm⟩
  exact ⟨F, (ha.eq_assemble H).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
