module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Eyepiece
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Tile
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus

/-! # Lit by an eyepiece -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false


variable {σ : Type} [Fintype σ] {d : σ → ℕ}

namespace Eyepiece

variable {G : Graph} {e : G.Map (x.scene U F m).seed}
    (k : Eyepiece e t a d) (v : Monocle t U F a m)

variable {w : G.Obj} {y : ℚ} {c z : Seal.Mode}
  {B : (x.venue U c F m).C.Obj}
  {f : B ⟶ ((x.scene U F m).gen c).obj (e.obj w)}

lemma litBy [CastLaw] [Service] [PackLaw] [CanvasLaw] [Test.RFLaw]
    {b s} (hb : t.Backed U F a m b s)
    (soft : ∃ z, k.s.Soft F.cone z)
    (hf : Wh t U F a m c z (e.obj w) y f) (hy : 0 ≤ y)
    {Y : Mint (bare x U F m).studio.heart} {r} (good : Y.Good r) :
    LitBy (M := silver Y.metal) (clasp t a e)
      ((k.paidRoll.post (v.mint Y).up).post (silverIn Y.metal).h)
      w (tooth t a e w hy)
      (x.venue U c F m) (((x.scene U F m).gen c).pre e) k.s f := by
  obtain ⟨_,recovers⟩ := hf
  obtain ⟨_,so,draws⟩ := (hb.life.polished.feeds z k.valid).feeds (v.good good)
  obtain ⟨_,p⟩ := soft
  refine Recover.litBy recovers (hb.valid c z).staffed so
    (hb.valid c z).license k.route p (v.good good).metal draws (Iso.refl _) ?_
  exact ⟨Iso.refl _, (Category.comp_id _).trans (Category.id_comp _).symm⟩

end Eyepiece
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
