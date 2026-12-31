module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Focus.FocusView

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

open GD Rain Ordnance
variable {R : Roster} {S : Shape R}
  {D : Setting R}

namespace Clasp.Focus

variable {a : ℕ} {c : Clasp S} {X : Film D S} {e : (X.O.level : ℕ∞) ≤ c.l}
  {s : X.Y.gd.Pixel} {d : D.Stone}
  (F : c.Focus a X.O.level) (q : c.Choice X.screen e d)
  {A B : R.Alg}


local notation "ℒ" => c.lens X e s d
local notation "𝒫" => X.r.piece s a d

def beam : (𝒫).space ⟶ ℒ where
  app {A} x := (ℒ).map (core.proj R.p A) (F.casts q x.1 x.2).choose
  naturality φ x := by
    rw [← Space.map_comp, ← core.map_proj, (ℒ).map_comp]
    congr 1
    exact F.note_unique (F.casts q _ ((𝒫).space.map φ x).2).choose_spec
      (F.note_map (F.casts q x.1 x.2).choose_spec _)

lemma over : F.beam q ≫ c.see X e s d = (𝒫).map :=
  hom_ext fun _ x => congrArg (X.Y.space.map _) (F.casts q x.1 x.2).choose_spec.pt

variable [PerfectRing A R.p]

lemma note_beam (x : (𝒫).space A) :
    F.Note ((𝒫).root x) ((F.beam q).app x) :=
  F.note_map (F.casts q x.1 x.2).choose_spec _

lemma lift_badge (y : ℒ A) {b} (k : F.aligns b y.1.1.2) :
    ∃ x, (F.beam q).app x = y := by
  let w : RootPt X.Y A :=
    ⟨b,y.1.1.1,(b.forget_low e).symm.trans ((congrArg _ (F.low k)).trans y.1.2.symm)⟩
  let h := (F.test q y.1 w rfl k).mp y.2
  refine ⟨(𝒫).of w h,F.note_unique (F.note_beam q _) ?_⟩
  rw [MarkerPiece.root_of]
  exact ⟨rfl,k⟩

lemma lift_ray (y : ℒ A) : FLocal A fun φ => ∃ x, (F.beam q).app x = (ℒ).map φ y := by
  obtain ⟨B,hB,φ,flat,surj,b,k⟩ := F.lift y.1.1.2
  obtain ⟨x,h⟩ := F.lift_badge q ((ℒ).map φ y) k
  let cov : FlatCover A := {
    I := Unit
    B _ := B
    f _ := φ
    flat _ := flat
    cover p := ⟨(), surj p⟩ }
  exact ⟨cov,fun _ _ ψ => ⟨(𝒫).space.map ψ x, by rw [(F.beam q).naturality,h,(ℒ).map_comp]⟩⟩

end Clasp.Focus
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
