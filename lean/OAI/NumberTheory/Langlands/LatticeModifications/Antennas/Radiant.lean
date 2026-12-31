module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Clear
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Stairs

/-! # Clarity on an entering stencil -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Probe

/-- One probe light works at every price induced by the stencil. -/
structure Radiant {ι σ : Type} [Fintype σ] {d : σ → ℕ} {L : Lab ι} {M : Metal}
    {G : Graph} (V : L.Venue) (s : Lab.Stencil σ ι)
    (x : V.C.Obj ⥤ Line ℚ d ⥤ M.C.Obj) (R : Roll G (Line ℚ d) M.C.Obj) : Prop where
  pos : (M.portrait d).Positive R
  glow : ∃ j : Light V.C M d, Light.Shines j L s V.P.price 1 ∧
    Nonempty (j.h ⋙ (M.portrait d).view ≅ x)

namespace Radiant

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ} {L : Lab ι} {M : Metal}
  {G : Graph} {V : L.Venue} {s : Lab.Stencil σ ι}
  {x : V.C.Obj ⥤ Line ℚ d ⥤ M.C.Obj} {R : Roll G (Line ℚ d) M.C.Obj}

lemma pre (h : Radiant V s x R) {G' : Graph} (u : G'.Map G) :
    Radiant V s x (R.pre u) :=
  ⟨positive_pre h.pos u,h.glow⟩

lemma clear [PricingAPI] (h : Radiant V s x R) (m : M.Good)
    {w} (hw : w ∈ upper) (hz : s.route w ∈ L.tube) :
    Clear m (V.P.price (s.route w)) w x R :=
  let ⟨_,i,a⟩ := h.glow
  ⟨h.pos,_, (i hw hz).shows m, a⟩

end Radiant

open PIT Lab

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}
variable (B : Playbill M D ι) (L : Lab ι) (a : Tuner B.edict d s)

lemma radiant [CanvasLaw] {b} (v : B.studio.Valid L b)
    (e : s.route.Enters (orthant σ) B.test.cone)
    {i : Mint B.reader.heart} (h : i.Good 1) :
    Radiant ((B.scene L).sec .direct) s (lineView B L a i) ((logbook B a).post i.up) where
  pos := ⟨v.toCorrect.high a.pencil e,fun _ => (i.lift _).2⟩
  glow := ⟨_,v.shines .direct h a.pencil,⟨
    Functor.isoWhiskerRight ((B.studio.look i L .direct).hComp (a.pencil.light i.metal)) _ ≪≫
    Functor.isoWhiskerLeft _ (a.pencil.light_iso _)⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
