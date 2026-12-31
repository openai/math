module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Player
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Scalar whistles -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Pocket
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
variable {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable (s : Mor (unit d r) (unit d r)) {X Y : S}

abbrev clapBell : Mor (F (tUnit S)) (F (tUnit S)) := (forget d r).map s

abbrev ringBell (X : S) := (spool d r X).play s

lemma toll (X : S) :
    F.map (tRUnit X).hom ≫ₐ ringBell s X =
      A.wl X (clapBell s) ≫ₐ F.map (tRUnit X).hom :=
  (spool d r X).stop.hom_inv_seq _

lemma bridgeBell (f : Mor (X ⊗ₒ tUnit S) Y) :
    F.map f ≫ₐ ringBell s Y = A.wl X (clapBell s) ≫ₐ F.map f := by
  have h := Mor.pre (F.map (tRUnit X).hom) (play_nat d r ((tRUnit X).inv ≫ₐ f) s)
  rw [AF.map_seq,Mor.seq_assoc _ (F.map f), raₐ% toll,← Mor.seq_assoc,
    ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_seq, ← Mor.seq_assoc (F.map _),
    ← AF.map_seq, IsoA.hom_inv, AF.map_aid,Mor.aid_seq] at h
  exact h



lemma wl_bell (X Y : S) :
    A.wl X (ringBell s Y) = ringBell s (X ⊗ₒ Y) := by
  apply (F.iso (tLeft X |>.iso (tRUnit Y))).hom_isIso.cancel_left.mp
  apply (F.iso (tAssoc X Y (tUnit S))).hom_isIso.cancel_left.mp
  change F.map (tAssoc _ _ _).hom ≫ₐ F.map (X ◁ₐ (tRUnit Y).hom) ≫ₐ _ =
     F.map _ ≫ₐ F.map (X ◁ₐ (tRUnit Y).hom) ≫ₐ _
  rw [← Mor.seq_assoc _ _ (ringBell s (X ⊗ₒ Y)),← AF.map_seq,bridgeBell,
    ← Active.wl_passive,← Active.wl_seq,toll,A.wl_seq,A.wl_passive,
    ← Mor.seq_assoc,← Active.wl_assoc,Mor.seq_assoc,← AF.map_seq]

lemma wr_bell (X Y : S) :
    A.wr (ringBell s X) Y = ringBell s (X ⊗ₒ Y) := by
  apply (F.iso (tBraid Y X)).hom_isIso.cancel_left.mp
  rw [AF.iso_hom,← Active.wl_braid,wl_bell,play_nat]

lemma commuteBell {g : Mor (F X) (F Y)}
    (h : g ≫ₐ ringBell s Y = ringBell s X ≫ₐ g) :
    A.Commute g (clapBell s) := by
  unfold Active.Commute
  apply (F.iso (tRUnit Y)).hom_isIso.cancel_right.mp
  rw [AF.iso_hom,Mor.seq_assoc,← toll,← Mor.seq_assoc,A.wr_unit,Mor.seq_assoc,h,
    raₐ% toll,Mor.seq_assoc,A.wr_unit]


lemma supportBell (X : S) : d.Supports r (ringBell s X) :=
  (d.supports_passive _ _).seq
    ((dSupports.wl _).seq (d.supports_passive _ _))
where
  dSupports : d.Supports r (clapBell s) := s.2

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
