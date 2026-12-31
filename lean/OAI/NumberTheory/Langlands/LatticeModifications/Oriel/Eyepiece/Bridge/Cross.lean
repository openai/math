module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Eyepiece.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Eyepiece.EyepieceLit

import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Shoot
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs

/-! # Crossing via a bridge -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


-- Station composites.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}
  {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {w : (x.scene U F m).seed.Obj}
  {b : x.Buttons} {s : ℕ → ℕ}
  {X : (x.venue U c F m).C.Obj} {f : X ⟶ ((x.scene U F m).gen c).obj w}
  {P Q R : Paint x m}

variable {n : T.Records} {G : Face}
    {e : (x.scene U F m).seed.Map (x.scene U G n).seed}
    {t : Narrow x} {a : ℚ}

variable {σ : Type} [Fintype σ] {d : σ → ℕ}

namespace Eyepiece

variable (k : Eyepiece e t a d) (dsp : Exhibit w c Y d)


namespace Bridge

variable {k dsp}
    (u : k.Bridge dsp) (v : Monocle t U G a n)

theorem cross [CastLaw] [Service] [PackLaw] [CanvasLaw] [Test.RFLaw] [WhAPI]
    {c' z : Seal.Mode} {y : ℚ}
    {j : ℕ} (pr : (bare x U F m).Production F.cone j) (staff : (x.venue U c F m).Staffed)
    (hb : t.Backed U G a n b s)
    (reaches : u.Reaches v y P)
    (ad : (x.venue U c' G n).P.Admits F.cone (F.route G))
    {F₀ r} (pt : (x.scene U F m).Points c (x.venue U c' G n) (F.route G)
      (((x.scene U G n).gen c').pre e) r F₀)
    (i : ((x.scene U F m).gen c).post F₀.h ≅ ((x.scene U G n).gen c').pre e)
    (hf : Carve U b s c F m w P f)
    {B : (x.venue U c' G n).C.Obj} {g : B ⟶ _}
    (hg : Wh t U G a n c' z (e.obj w) y g) :
    Same (F₀.h.map f ≫ i.hom.app w) g := by
  have ready := pr.valid
  have pos := (pr.toStocked.high dsp.pin u.enters).positive Y
  have ha := hb.choose_spec.lit.pos
  have stock := hb.life.polished.toStocked
  have hy : 0 ≤ y := by obtain ⟨h,-⟩ := hg; exact h
  refine shoot ready.ready dsp.good.metal staff (hb.valid c' z).staffed
    u.covers u.route ad pos pt i (ready.shines c dsp.good dsp.pin)
    dsp.frame (k.litBy v hb u.soft hg hy dsp.good) (u.tie v ha stock) ?_
  filter_upwards [dsp.checked hf,reaches] with h ck l _
  obtain ⟨slot,val,land⟩ := l
  exact ⟨val.live,u.tie_good v ha stock slot hy val land (ck slot)⟩

end Bridge
end Eyepiece
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
