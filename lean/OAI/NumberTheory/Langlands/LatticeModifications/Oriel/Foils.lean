module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Lathe
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Postmark

/-! # Duellist value at an ordinary packet -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {t : Narrow x}
  {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {w : (x.scene U F m).seed.Obj} {y : ℚ}
  {B : (x.venue U c F m).C.Obj}
  {f : B ⟶ ((x.scene U F m).gen c).obj w}
  (hb : t.Backed U F a m b s)
  (hf : Wh t U F a m c z w y f)

include hb hf
lemma foils [DayLaw] [CastLaw] [CanvasLaw] [WhAPI]
    {p} (one : (bare x U F m).test.rank p = 1)
    (live : Live F a (port U F m w p).tag.width y)
    (h : Ok U m (port U F m w p).box)
    {r : Receipts (x.machine m) (port U F m w p).box} (g : r.Valid U) :
    MvPolynomial.eval (rc (qr ((bare x U F m).test.label p))) (duelist w B) =
      (len _ (cut t U F a m y h r).obj : ℂ) - (len _ (vault U m h) : ℂ) := by
  have v := hb.choose_spec.age.polished.toProduction.valid
  let Y := (bare x U F m).studio.heart.mint
  have price : Y.Good 1 := (Heart.master _).toGood
  obtain ⟨S⟩ := v.sightline c price
  obtain ⟨l,_,H⟩ := WhAPI.records hb hf price S one live
  obtain ⟨i,_⟩ := H r g
  let j := Studio.Sightline.iso S w p l ≪≫ Y.up.mapIso
    (faceIso ((step x U).totalIso _ h))
  rw [duelist, map_sub]
  exact congrArg₂ (· - ·) (postmark v price one i) (postmark v price one j)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
