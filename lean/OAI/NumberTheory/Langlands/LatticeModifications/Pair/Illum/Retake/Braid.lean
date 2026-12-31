module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Retake.Square
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Stave

/-!
# Peering and arbitrary song compatibility for matched tags
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Retake

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section
variable {H J : Heart} {Y : Mint H} {Z : Mint J} {V : AF H.C J.C}
    {C D : DGCat.{0}} [Stable C] [Stable D]
    {x : C.triCat.ac} {s : D.triCat.ac}

/-- The tags correspond by an enhanced comparison's flash. -/
@[expose]
public def Track (p : Postage Y Z V) (l : Gear C Y.metal.C)
    (F : Gear C D) (k : Gear D Z.metal.C)
    (w : Mor (F.ac x) s) {r : H.C} (t : Mor (Y.H0 (l.ac x)) r)
    (u : Mor (Z.H0 (k.ac s)) (V r)) : Prop :=
  ∃ g : PrismGel p l F k,
    (g.flash.app x).hom ≫ₐ Z.H0.map (k.ac.map w) ≫ₐ u = V.map t

variable {p : Postage Y Z V} {l l₀ : Gear C Y.metal.C}
  {F : Gear C D} {k : Gear D Z.metal.C}
  {w : Mor (F.ac x) s} {r : H.C}

/-- A match via row changes yields tracking after incorporating them. -/
public lemma Match.rows {a : H.C} {b : J.C}
    {t : Mor (Y.H0 (l.ac x)) a} {u : Mor (Z.H0 (k.ac s)) b}
    (rl : IsoA a r) (rk : IsoA b (V r))
    {m} (h : Match p l F k w t u m)
    (hm : m = rk.hom ≫ₐ (V.iso rl).inv) :
    Track p l F k w (t ≫ₐ rl.hom) (u ≫ₐ rk.hom) := by
  subst m
  obtain ⟨g, h⟩ := h
  refine ⟨g, ?_⟩
  apply (V.iso rl).inv_isIso.cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, h, V.map_seq, Mor.seq_assoc]
  erw [(V.iso rl).hom_inv, Mor.seq_aid]

/-- Peer to a new viewer at the start. -/
public lemma Track.peer [Gear.Gels]
    {t : Mor (Y.H0 (l.ac x)) r} {u : Mor (Z.H0 (k.ac s)) (V r)}
    (peer : l₀.code = l.code)
    (h : Track p l F k w t u) :
    ∃ j : AI (l₀.ac.seq Y.H0) (l.ac.seq Y.H0),
      Track p l₀ F k w ((j.app x).hom ≫ₐ t) u := by
  obtain ⟨g, h⟩ := h
  obtain ⟨i, gel⟩ := Gear.Gels.code.mp peer
  let j := (aiso i).post Y.H0
  let g₀ : PrismGel p l₀ F k := ⟨_, (gel.post p.send).trans g.gel⟩
  have hf : (g₀.flash.app x).hom = V.map (j.app x).hom ≫ₐ (g.flash.app x).hom := by
    have n := p.fee.natural ((aiso i).app x).hom
    rw [AF.seq_map, AF.seq_map] at n
    change _ ≫ₐ Z.H0.map (p.send.ac.map ((aiso i).app x).hom ≫ₐ _) =
      _ ≫ₐ (p.fee.app _).hom ≫ₐ _
    erw [Z.H0.map_seq, ← Mor.seq_assoc, ← n, Mor.seq_assoc]
    rfl
  exact ⟨j, g₀, by rw [hf, Mor.seq_assoc, h, V.map_seq]⟩
end

variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  (r : V.Reindex U)
  {f : Starlight} {C : Ac.{0}} {x : C} {song : f.Song I → Mor x x}

/-- Effect on songs of a match as furnished by `Track.peer`.
`H` is the flash component and `w` the viewed door to the new seat. -/
public lemma on_song (e : Spool f U) (a b : Harp (U := U) song) (j : AI a.view b.view)
    {s y : f.E V} {H : Mor (f.slow r (a.view x)) y} {w : Mor y s}
    (tag : IsoA s (f.slow r (f.see U b.wire)))
    (endSong : f.Song J → Mor s s)
    (hears : ∀ t, endSong t ≫ₐ tag.hom = tag.hom ≫ₐ chord t (f.run r b.wire))
    (h : H ≫ₐ w ≫ₐ tag.hom = (f.slow r).map ((j.app x).hom ≫ₐ b.tag.hom)) :
    ∃ k : IsoA (f.slow r (f.see U a.wire)) s,
      (f.slow r).map a.tag.inv ≫ₐ H ≫ₐ w = k.hom ∧
      ∀ t, chord t (f.run r a.wire) ≫ₐ k.hom = k.hom ≫ₐ endSong t := by
  let d := (f.slow r).iso (a.tag.symm.trans ((j.app x).trans b.tag))
  let k := d.trans tag.symm
  have hd : k.hom ≫ₐ tag.hom = d.hom := by
    change (_ ≫ₐ tag.inv) ≫ₐ _ = _
    rw [Mor.seq_assoc, tag.inv_hom, Mor.seq_aid]
  refine ⟨k, ?_, fun t => ?_⟩
  · apply tag.hom_isIso.cancel_right.mp
    rw [hd, Mor.seq_assoc, Mor.seq_assoc, h, ← AF.map_seq]
    rfl
  · apply tag.hom_isIso.cancel_right.mp
    erw [Mor.seq_assoc _ k.hom, Mor.seq_assoc k.hom, hears, ← Mor.seq_assoc k.hom, hd]
    exact harp_eq r a b e j t

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Retake
