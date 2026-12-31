module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Ascent
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Ready

/-! # The last existence seam -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Supply Emission XP Pair Flight Lab Probe PIT

class Loft : Prop where
  cheap [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T}
    {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
    {b : x.Buttons} {s : ℕ → ℕ}
    {c z : Seal.Mode}
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    {r : Rig t U F a m b s c z d} {E : Ac.{0}} [Abel E] [Measured E]
    (o : r.Ride E) (w) {y} (hy : 0 ≤ y) :
    r.Weather w y o.q → o.Cheap w hy

variable [DayLaw] [CastLaw] [Service] [CanvasLaw] [IrisAPI] [HoodAPI] [MonocleAPI]
  [PackLaw] [PricingAPI] [ComparisonAPI] [SkyAPI] [SealLaw] [Loft]


lemma existsWh [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {t : Narrow x} {U F a m b s}
      (hb : t.Backed U F a m b s)
      {c : Seal.Mode} (hc : c.up) (z : Seal.Mode) (w : (x.scene U F m).seed.Obj)
      (y : ℚ) (hy : 0 ≤ y) :
    ∃ (B : (x.venue U c F m).C.Obj) (f : B ⟶ ((x.scene U F m).gen c).obj w),
      Wh t U F a m c z w y f := by
  obtain ⟨_,_,_,⟨r⟩⟩ := readyRig hb hc z
  obtain ⟨q,p⟩ := (r.weather w hy).exists
  obtain ⟨_,_,_,o,rfl⟩ := r.ride q
  exact o.lift w hy p (Loft.cheap o w hy p)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
