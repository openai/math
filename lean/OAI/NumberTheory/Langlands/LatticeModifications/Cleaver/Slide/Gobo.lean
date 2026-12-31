module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Login
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast

/-! # Revising a slider on the same machine -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
open PIT _root_.CategoryTheory Probe

variable {I D E ι κ : Type} [AddCommGroup D] [AddCommGroup E] {M : Machine I}
variable {B : Playbill M D ι} {C : Playbill M E κ}
variable {σ : Type} [Fintype σ] {d : σ → ℕ}
variable {t : Ruler M D (Line ℚ d)} {u : Ruler M E (Line ℚ d)}
variable {p : Lab.Stencil σ ι} {q : Lab.Stencil σ κ}

theorem castMap (h : B.Cast) (k : t.Calibrated B.edict p)
    (i) {a b} (f : a ⟶ b)
    (x : (B.studio.film k.pencil).live i a)
    (y : (B.studio.film k.pencil).live i b) :
    (B.studio.film k.pencil).map i f =
      ((Abacus.mk B.stamp t).roll B).map i f :=
  h.map i (p := k.pencil.f.obj _) (q := k.pencil.f.obj _) (k.go f) x y

variable {e : B.seeds.Map C.seeds} {α : AF B.reader.heart.C C.reader.heart.C}

def gobo (h : B.Cast) (g : C.Cast) (k : t.Calibrated B.edict p) (l : u.Calibrated C.edict q)
    (w : (((Abacus.mk C.stamp u).roll C).pre e).Match
      (((Abacus.mk B.stamp t).roll B).post α.inRoll)) :
    ((C.studio.film l.pencil).pre e).Match
      ((B.studio.film k.pencil).post α.inRoll) where
  live := w.live
  iso := w.iso
  edge := w.edge
  test i {_ _} f x y := by
    change (C.studio.film l.pencil).map (e.obj i) f ≫ _ =
      _ ≫ α.inRoll.map ((B.studio.film k.pencil).map i f)
    rw [castMap g l _ _ (w.live x) (w.live y), castMap h k _ _ x y]
    exact w.test i f x y

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
