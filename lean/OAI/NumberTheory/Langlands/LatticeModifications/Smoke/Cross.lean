module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Refine
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-! Commuting a pad past an external spectator -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open CategoryTheory.Langlands

open Pair Pair.Illum Filter Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J K : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} (e : Spool f U)

local notation "P" => U.ranked (fun _ => f.H)
local notation "Q" => U.ranked (fun _ => f.W.C)
local notation "F" => e.toEcho.F
local notation "A" => e.toEcho.A
local notation "S" => e.z.act
local notation "Δ" => U.rankedDiagT f.H

variable {X Y Z : (U.ranked (fun _ => f.W.C)).cat}

variable {e} (w : Window e X) {d : f.A U} (u : IsoA (e.toEcho.F (tUnit _)) (e.toEcho.F d))

abbrev Window.prepend : Window e X :=
  ⟨_,(w.pad u).slot.trans ((F).iso (tBraid w.x d))⟩

lemma trace_braid :
    Trace (w.pad u) (w.prepend u) (aid X) (fun i => (tBraid (w.x.rep i) (d.rep i)).hom) :=
  Mor.aid_seq _

private lemma charge (x : f.A U) :
    ((A).addIso u x).hom ≫ₐ (F).map (tBraid x d).hom =
      (F).map (tLUnit x).inv ≫ₐ (A).wr u.hom x := by
  have h : (tRUnit x).inv ≫ₐ (tBraid x (tUnit _)).hom = (tLUnit x).inv := by
    apply (tLUnit x).hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc,tBraid_tLUnit,IsoA.inv_hom,IsoA.inv_hom]
  change ((F).map _ ≫ₐ (A).wl x _) ≫ₐ _ = _
  rw [Mor.seq_assoc,(A).wl_braid,← raₐ% (F).map_seq,h]

private lemma seat :
    (w.prepend u).slot.hom = w.slot.hom ≫ₐ (F).map (tLUnit w.x).inv ≫ₐ (A).wr u.hom w.x := by
  rw [← charge,← Mor.seq_assoc]
  rfl

private lemma coeff (x a : f.A U) :
    (A).wr ((F).map (tLUnit x).inv ≫ₐ (A).wr u.hom x) a ≫ₐ (F).map (tAssoc d x a).hom =
      (F).map (tLUnit (x ⊗ₒ a)).inv ≫ₐ (A).wr u.hom (x ⊗ₒ a) := by
  have h : (tLUnit x).inv ▷ₐ a ≫ₐ (tAssoc (tUnit _) x a).hom =
      (tLUnit (x ⊗ₒ a)).inv := by
    apply (tLUnit (x ⊗ₒ a)).hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc,tAssoc_tLUnit]
    simp [tMap_seq_tMap]
  rw [(A).wr_seq,Mor.seq_assoc,(A).wr_assoc,(A).wr_passive,← raₐ% (F).map_seq,h]

lemma trace_cross (a : f.A U) :
    Trace ((w.prepend u).add a) ((w.add a).prepend u) (aid _)
      (fun i => (tAssoc (d.rep i) (w.x.rep i) (a.rep i)).hom) := by
  erw [Trace,Mor.aid_seq,seat]
  change ((S).map w.slot.hom (aid a) ≫ₐ (e.q.zip w.x a).hom) ≫ₐ _ =
    ((S).map (w.prepend u).slot.hom (aid a) ≫ₐ (e.q.zip (d ⊗ₒ w.x) a).hom) ≫ₐ
      (F).map (tAssoc ..).hom
  erw [seat]
  conv_rhs => rw [← Mor.aid_seq (aid a),(S).map_seq,Mor.seq_assoc]
  erw [Mor.seq_assoc,Mor.seq_assoc,raₐ% e.z.wr,coeff]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
