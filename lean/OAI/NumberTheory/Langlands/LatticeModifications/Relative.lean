module

public import OAI.NumberTheory.Langlands.LatticeModifications.Actor
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedOrientation
public import OAI.NumberTheory.Langlands.AG.GD.Action.Equivariant.RelativeAction

/-! # Relative action on markers -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E} {u v w : List (Step n E)}
    {a b : ℕ} {t t' l l' s s' : ℕ∞}
    {A B : CommAlgCat.{0} k} {X Y : Space k}

variable (r : MarkRange w a t l) {f : X ⟶ marked p k σ w}
    (hf : marked.MapsBounded f a) (H : uAtlas.Room w l s)

variable (p k σ) in
abbrev uAtlas.lowerGD (H' : uAtlas.Room w l' s') (el : l' ≤ l) (es : s' ≤ s) :=
  (equivariant_lower p k σ H H' el es).map

namespace uBranch

def rel : (uAtlas.action p k σ H).gd.Action (project t l f) :=
  (equivariant_project r hf H).onRelative

variable (p k σ) in
abbrev pieceRel : (uAtlas.action p k σ H).gd.Action (pieceProject p k σ w a t l) :=
  rel r marked.mapsBounded_piece H

lemma rel_lower (r' : MarkRange w a t' l') (H' : uAtlas.Room w l' s')
    (et : t' ≤ t) (el : l' ≤ l) (es : s' ≤ s) :
    (rel r hf H).Equivariant (rel r' hf H')
      (uAtlas.lowerGD p k σ H H' el es) (lowerOver f et el) :=
  ⟨fun _ => rfl, fun _ _ _ => lowerOver_move r hf H _ _ _ r' ..⟩

lemma rel_map (r' : MarkRange w b t l)
    {g : Y ⟶ marked p k σ w} (hg : marked.MapsBounded g b) (x : X ⟶ Y) (e : x ≫ g = f) :
    (rel r hf H).Equivariant (rel r' hg H) (GD.refl _) (map t l x e) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
