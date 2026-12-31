module

import OAI.NumberTheory.Langlands.PriceCuts

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Tiling
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gap
public import OAI.NumberTheory.Langlands.PaymentCollect

/-! # Gap movement, in terms of collected charge -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

variable [WhAPI] [BureauAPI] [TileAPI]
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {b : x.Buttons} {s : ℕ → ℕ}
  {c c' : Seal.Mode} {F G : Face} {m n : T.Records}
  {P : Paint x m} {Q : Paint x n}

/-- Tile and change paint. -/
theorem gap_tile {r u : ℝ}
    (a : Theme.Records.Augment U F m G n r) (d : (x.stage U).Admits c' F G n)
    (hc : c.up) (hc' : c'.up)
    (j : (x.stage U).Includes F m G n)
    {k} (pt : (x.scene U F m).Points c (x.venue U c' G n) (F.route G)
      (via U c' F m G n j) u k)
    (p : BackedPaint U b s F m P) (q : BackedPaint U b s G n Q)
    (o : Overlap U F m n P Q)
    (w : (x.scene U F m).seed.Obj)
    {z} (hz : IsCharge (C := (x.venue U c' G n).C.triCat) z)
    (rate : ℝ) :
    gap x U b s c F m w P (k.collect rate z) =
      rate⁻¹ • gap x U b s c' G n ((j.seeds F.plainHead.eff).obj w) Q z := by
  obtain ⟨_,_,h⟩ := p.exists_carve hc w
  obtain ⟨_,_,l⟩ := q.exists_carve hc' ((j.seeds F.plainHead.eff).obj w)
  obtain ⟨i⟩ := pt.gen
  obtain ⟨e,-⟩ := TileAPI.tiles b s c a d j pt i _ _ h l o
  rw [h.gap_eq (hz.collect k rate),l.gap_eq hz,DMap.collect_apply,DMap.collect_apply,
      hz.iso e,smul_sub]
  congr 2
  exact hz.iso (Graph.Rep.isoAt i w)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
