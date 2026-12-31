module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Press
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Issuing multiplier receipts

Receipts are obtained for any salable parameter cut (using the cover property)
in a ready depot. Besides specialization results, they give an exact landing
statement (`Dives`) at the actor.

At the full parameter, an ambient rotor has a receipt too.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
section
open scoped Ac

variable {N C : Ac} [Tensor N] [Abel C] [Measured C]

namespace Palet

open CategoryTheory.Langlands

variable {G : Palet N C}
variable {Y F : N} {S : G.Cut (Y ⊗ₒ F)} {x : Spigot Y}

theorem floats_unit (G : Palet N C) : G.Floats (tUnit N) :=
  ⟨G.unit_rank, _, G.unit_rank, ⟨(tLUnit _).symm⟩⟩

theorem Floats.tensor {E : N} (h : G.Floats F) (h' : G.Floats E) : G.Floats (F ⊗ₒ E) := by
  obtain ⟨D,hD,⟨i⟩⟩ := h.absorb
  obtain ⟨D',hD',⟨j⟩⟩ := h'.absorb
  refine ⟨by rw [G.isRank.tensor, h.rank, h'.rank, mul_one], D ⊗ₒ D',
    by rw [G.isRank.tensor, hD, hD', mul_one], ⟨?_⟩⟩
  exact (i.tensor j).trans ((tAssoc ..).trans
    (((tLeft F).iso ((tAssoc ..).symm.trans
      ((((tRight D').iso (tBraid D E))).trans (tAssoc ..)))).trans
        (tAssoc ..).symm))

variable {P : N}

/-- Charge on the output side of a probe may be absorbed after a battery,
giving a square multiplier. This choice need not know any evaluation. -/
theorem wrap (r : N → ℝ) (p : Mor P (Y ⊗ₒ F)) (w : Spigot P)
    (h : ∃ D, r D = 1 ∧ Nonempty (IsoA D (F ⊗ₒ D))) :
    ∃ (x : Spigot Y) (D : N) (_ : r D = 1)
      (i : IsoA x.carrier (w.carrier ⊗ₒ D))
      (j : IsoA x.carrier (F ⊗ₒ (w.carrier ⊗ₒ D))),
      x.val ≫ₐ Y ◁ₐ j.hom ≫ₐ (tAssoc ..).inv =
        i.hom ≫ₐ w.val ▷ₐ D ≫ₐ (tAssoc ..).hom ≫ₐ p ▷ₐ (w.carrier ⊗ₒ D) := by
  obtain ⟨D,hD,⟨f⟩⟩ := h
  let M := w.carrier
  let j : IsoA (M ⊗ₒ D) (F ⊗ₒ (M ⊗ₒ D)) :=
    ((tLeft M).iso f).trans ((tAssoc ..).symm.trans
      (((tRight D).iso (tBraid ..)).trans (tAssoc ..)))
  let e := ((tLeft Y).iso j).trans (tAssoc ..).symm
  let g := aid _ ≫ₐ w.val ▷ₐ D ≫ₐ (tAssoc ..).hom ≫ₐ p ▷ₐ (M ⊗ₒ D)
  refine ⟨⟨_, g ≫ₐ e.inv⟩, D, hD, .refl _, j, ?_⟩
  change (g ≫ₐ e.inv) ≫ₐ e.hom = g
  rw [Mor.seq_assoc, e.inv_hom, Mor.seq_aid]

theorem Dives.drop {D : N} (hD : G.rank D = 1)
    (hx : G.Dives (F ⊗ₒ D) (G.swell S D) x) : G.Dives F S x := by
  obtain ⟨E,hE,j,h⟩ := hx.witness
  refine ⟨hx.rank, D ⊗ₒ E, by rw [G.isRank.tensor, hE, hD, mul_one],
    j.trans (tAssoc ..), ?_⟩
  have s := (G.moves_map (G.wr S D) (tAssoc ..).hom_isIso).inv
  have t := (s.wr E).seq (G.assoc_wr_wr ..)
  apply (G.moves_aid ⊤).word t h
  simp only [IsoA.trans]
  have pent := congrArg
    (fun f => (tAssoc Y F D).inv ▷ₐ E ≫ₐ f)
    (tPentagon Y F D E)
  rw [← raₐ% wr_seq, IsoA.inv_hom, tMap_aid, Mor.aid_seq] at pent
  rw [Mor.seq_assoc, Mor.seq_assoc, Mor.aid_seq, wl_seq]
  apply (tAssoc Y F (D ⊗ₒ E)).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  rw [← pent, IsoA.inv_hom_seq]

theorem exists_reads (hF : G.Floats F) (rotors : Spigot.Supply G.rank)
    (p : Mor P (Y ⊗ₒ F)) : ∃ x, G.Reads F p x := by
  obtain ⟨w,hw⟩ := rotors P
  obtain ⟨x,D,hD,hx⟩ := wrap _ p w hF.absorb
  exact ⟨x,w,hw,D,hD,hx⟩

theorem Reads.dives {p : Mor P (Y ⊗ₒ F)} (hx : G.Reads F p x) :
    G.Dives F (G.map p ⊤) x := by
  obtain ⟨w,hw,D,hD,i,j,e⟩ := hx
  have h : G.rank (w.carrier ⊗ₒ D) = 1 := by rw [G.isRank.tensor, hw.rank, hD, mul_one]
  refine ⟨(G.isRank.iso i).trans h, _, h, j, ?_⟩
  rw [e, map_seq, map_seq, map_seq, ← map_wr, wr_top]
  exact G.map_mono _ le_top

/-- A rotor can be read at a trivial battery. -/
theorem reads_unit (hx : x.Rotor G.rank) (e : IsoA F (tUnit N)) :
    ∃ p : Mor Y (Y ⊗ₒ F), p.IsIso ∧ G.Reads F p x := by
  let p := ((tLeft Y).iso e).trans (tRUnit _)
  let T := x.carrier ⊗ₒ tUnit N
  let q := ((tRight T).iso e).trans (tLUnit _)
  let u := tRUnit x.carrier
  refine ⟨p.inv, p.inv_isIso, x, hx, tUnit N, G.unit_rank, u.symm, (q.trans u).symm, ?_⟩
  have k : p.hom ▷ₐ T = (tAssoc Y F T).hom ≫ₐ Y ◁ₐ q.hom := by
    change (Y ◁ₐ e.hom ≫ₐ (tRUnit Y).hom) ▷ₐ T =
      (tAssoc ..).hom ≫ₐ Y ◁ₐ (e.hom ▷ₐ T ≫ₐ (tLUnit _).hom)
    rw [wr_seq, ← tTriangle, raₐ% tAssoc_nat, wl_seq]
  have hi : (p.hom ▷ₐ T ≫ₐ Y ◁ₐ u.hom).IsIso :=
    ((tRight T).map_isIso p.hom_isIso).seq ((tLeft Y).map_isIso u.hom_isIso)
  apply hi.cancel_right.mp
  simp only [IsoA.symm_hom, Mor.seq_assoc]
  erw [← raₐ% wr_seq, IsoA.inv_hom, tMap_aid, Mor.aid_seq]
  erw [tAssoc_tRUnit, tRUnit_nat, IsoA.inv_hom_seq]
  erw [k, Mor.seq_assoc, IsoA.inv_hom_seq, ← wl_seq, ← wl_seq,
    IsoA.inv_hom, tMap_aid, Mor.seq_aid]

end Palet

namespace Mirror

variable {G : Palet N C} {L : Shop G}
variable {Y E : N} {S : G.Cut (Y ⊗ₒ E)} {x : Spigot Y}

/-- Issuance. -/
theorem Shop.issue (r : L.Ready) (he : G.rank E = 1) (hs : L.sal S) :
    ∃ x, L.Receipt E S x := by
  obtain ⟨F,P,hf,p,hp,e⟩ := r.covers hs
  obtain ⟨x,h⟩ := Palet.exists_reads ((r.floats he).tensor (r.floats hf))
    r.rotors (p ≫ₐ (tAssoc ..).hom)
  exact ⟨x, hs, he, F, P, hf, p, .inl hp, e, h⟩

theorem Shop.Receipt.dives (h : L.Receipt E S x) : G.Dives E S x := by
  obtain ⟨F,_,hf,_,_,e,t⟩ := h.voucher
  have a := t.dives
  rw [G.map_seq, e] at a
  exact Palet.Dives.drop hf a

theorem Shop.receipt_rotor (L : Shop G) (hx : x.Rotor G.rank) :
    L.Receipt (tUnit N) ⊤ x := by
  obtain ⟨p,hi,hp⟩ := Palet.reads_unit hx (tLUnit _)
  have hi' := hi.seq (tAssoc ..).inv_isIso
  refine ⟨L.top _, G.unit_rank, tUnit N, Y, G.unit_rank, _, .inr hi', ?_, ?_⟩
  · rw [G.map_top hi', G.wr_top]
  · rwa [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

end Mirror

end

namespace Mirror.Depot

open scoped Ac
variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable {G : Palet N C} {D : Depot G}
variable {Y E : N} {S : G.Cut (Y ⊗ₒ E)} {x : Spigot Y}

/-- Issuance (at an actor). -/
theorem issue (r : D.Ready) (he : G.rank E = 1) (hs : D.sal S) :
    ∃ x, D.Receipt E S x := by
  obtain ⟨x,hx⟩ := Shop.issue (G := D.g) (Y := D.ink.of Y) (E := D.ink.of E) (S := S) r he hs
  exact ⟨⟨D.ink.incl x.carrier, D.ink.incl.map x.val⟩, D.ink.allows_incl _, hx⟩

theorem Receipt.dives (h : D.Receipt E S x) : G.Dives E S x := by
  obtain ⟨hr,E,hE,i,t⟩ := h.ink.dives
  exact ⟨hr, D.ink.incl E, hE, D.ink.incl.iso i, t⟩

/-- Ambient rotor issued through the whole parameter. -/
theorem Script.receipt_rotor {K : Ac.{0}} [Tensor K] {F : TFun K N}
    (s : D.Script F) {P : K} {w : Spigot P} (hw : w.Hot)
    (hr : G.rank (F w.carrier) = 1) :
    D.Receipt (tUnit N) ⊤ (w.map F.toSTFun) :=
  ⟨D.ink.seq (s.arrow _) (s.mul ..).2,
    D.shop.receipt_rotor (x := w.map s.write.toSTFun) ⟨hw.map _, hr⟩⟩

end Mirror.Depot
end OAI.NumberTheory.Langlands.LatticeModifications
