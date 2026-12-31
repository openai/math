module

public import OAI.NumberTheory.Langlands.LabelTensor
public import OAI.NumberTheory.Langlands.TensorPP.InsertPP
import OAI.NumberTheory.Langlands.Ctx.Coherence

/-!
# Positional calculus for labels

* `m.place e L`: cylinder a label along a positional embedding of contexts.
* `Meter.place_place`: compositionality.
* `Meter.place_cyl`, etc.: naturality of cylinders for embeddings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C}
  {α : Type*} {X Y Z : Ctx α} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

namespace WireSys

variable (S)

/-- Positional embedding as rank hom. -/
def rankPlace (e : X.Emb Y) (L : α → C) :
    RankHom (S.pred (X.eval L)) (S.pred (Y.eval L)) :=
  (S.rankIso (e.split.iso.coh L)).comp (S.rankCyl _)

@[simp] theorem rankPlace_apply (e : X.Emb Y) (L : α → C) (x) :
    S.rankPlace e L x = S.ten.insert e L x := rfl

theorem rankPlace_pos (e : X.Emb Y) {L : α → C} (h : 0 < S.mass (Y.eval L)) :
    0 < (S.rankPlace e L).scale := by
  have he := (S.rankPlace e L).rk_apply ⊤
  rw [map_top, S.rk_top, S.rk_top] at he
  exact pos_of_mul_pos_left (he ▸ h) (S.mass_nonneg _)

end WireSys

namespace Meter

/-- Embed label along a positional embedding. -/
abbrev place (e : X.Emb Y) (L : α → C) (m : S.Label (X.eval L) A) :
    S.Label (Y.eval L) A :=
  m.push (S.rankPlace e L)

variable (L : α → C) (m : S.Label (X.eval L) A)

theorem cell_place (e : X.Emb Y) (D) :
    (m.place e L).cell D = S.ten.insert e L (m.cell D) := rfl

theorem law_place (e : X.Emb Y) (h : 0 < S.mass (Y.eval L)) :
    (m.place e L).law = m.law :=
  m.law_push (S.rankPlace_pos e h)

theorem place_refl : m.place (.refl X) L = m :=
  Meter.ext fun _ _ ↦ S.ten.insert_refl ..

theorem place_inl (Y : Ctx α) : m.place (.inl X Y) L = m.cyl (Y.eval L) :=
  Meter.ext fun _ _ ↦ S.ten.insert_inl ..

theorem place_inr (Y : Ctx α) : m.place (.inr Y X) L = m.lcyl (Y.eval L) :=
  Meter.ext fun _ _ ↦ S.ten.insert_inr ..

theorem place_iso (e : X.Iso Y) : m.place e.emb L = m.iso (e.coh L) :=
  Meter.ext fun _ _ ↦ S.ten.insert_iso ..

theorem place_place (e : X.Emb Y) (f : Y.Emb Z) :
    (m.place e L).place f L = m.place (e.trans f) L :=
  Meter.ext fun _ _ ↦ (S.ten.insert_trans ..).symm

variable {X' Y' Z' : Ctx α}

theorem place_cyl (e : X.Emb X') (f : Y.Emb Y') :
    (m.cyl (Y.eval L)).place (e.pair f) L = (m.place e L).cyl (Y'.eval L) := by
  rw [← place_inl, ← place_inl, place_place, place_place]; rfl

theorem place_lcyl (e : X.Emb X') (f : Y.Emb Y') :
    (m.lcyl (Y.eval L)).place (f.pair e) L = (m.place e L).lcyl (Y'.eval L) := by
  rw [← place_inr, ← place_inr, place_place, place_place]; rfl

open Ctx

theorem place_braid (p : S.Label ((X.pair Y).eval L) A) :
    p.place (Iso.braid X Y).emb L = p.iso (tBraid ..) := by
  rw [place_iso, Iso.coh_braid]

variable (p : S.Label ((X.pair Y).eval L) A)

theorem place_12 (Z : Ctx α) :
    p.place (.pair (.refl X) (.inl Y Z)) L = p.cyl12 (Z.eval L) := by
  have he : Emb.pair (.refl X) (.inl Y Z) =
      .trans (.inl _ _) (Iso.assoc X Y Z).emb :=
    Emb.ext (by rintro (_ | _) <;> rfl)
  rw [he, ← place_place, place_inl, place_iso, Iso.coh_assoc, cyl12_eq]

theorem place_13 (Z : Ctx α) :
    p.place (.pair (.refl X) (.inr Z Y)) L = p.cyl13 (Z.eval L) := by
  have he : Emb.pair (.refl X) (.inr Z Y) =
      .trans (.pair (.refl X) (.inl Y Z)) (Iso.pair (.refl X) (.braid Y Z)).emb :=
    Emb.ext (by rintro (_ | _) <;> rfl)
  rw [he, ← place_place, place_12, place_iso, Iso.coh_pair, Iso.coh_refl, Iso.coh_braid, cyl13_eq]

theorem place_cyl12 (e : X.Emb X') (f : Y.Emb Y') (g : Z.Emb Z') :
    (p.cyl12 (Z.eval L)).place (e.pair (f.pair g)) L =
      (p.place (e.pair f) L).cyl12 (Z'.eval L) := by
  rw [← place_12, ← place_12, place_place, place_place]
  exact congrArg (fun h ↦ p.place h L) (Emb.ext (by rintro (_|_) <;> rfl))

theorem place_cyl13 (e : X.Emb X') (f : Y.Emb Y') (g : Z.Emb Z') :
    (p.cyl13 (Z.eval L)).place (e.pair (g.pair f)) L =
      (p.place (e.pair f) L).cyl13 (Z'.eval L) := by
  rw [← place_13, ← place_13, place_place, place_place]
  exact congrArg (fun h ↦ p.place h L) (Emb.ext (by rintro (_|_) <;> rfl))

variable (n : S.Label (Y.eval L) B) {e : X.Emb Z} {f : Y.Emb Z}

theorem place_join_left (h : e.Disjoint f) :
    (m.cyl (Y.eval L)).place (e.join f h) L = m.place e L := by
  rw [← place_inl, place_place]; rfl

theorem place_join_right (h : e.Disjoint f) :
    (n.lcyl (X.eval L)).place (e.join f h) L = n.place f L := by
  rw [← place_inr, place_place]; rfl

theorem commute_place [S.Independent] (h : e.Disjoint f) :
    (m.place e L).Commute (n.place f L) := by
  rw [← place_join_left L m h, ← place_join_right L n h]
  exact (m.commute_cyl_lcyl n).push _

end Meter

@[simp] theorem WireSys.Emb.label_place (f : S.Emb T) (e : X.Emb Y) (L : α → C)
    (m : S.Label (X.eval L) A) :
    f.label (m.place e L) = (f.label m).place e L :=
  Meter.ext fun _ _ ↦ f.compat.insert e L _

end OAI.NumberTheory.Langlands
