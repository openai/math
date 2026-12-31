module

public import OAI.NumberTheory.Langlands.Recording.Wire
public import OAI.NumberTheory.Langlands.AF.Scales.BiproScore

/-!
# Functoriality of events and wires
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

variable {C D : Ac} {I S : Type*} [Finite S]

theorem event_natural {X Y : S → C} (a : ∀ s, Mor (X s) (Y s)) (p : S → Perm I) (i j : I) :
    event X p i j ≫ₐ bipro.map a = bipro.map a ≫ₐ event Y p i j := by
  unfold event
  rw [bipro.map_seq_map, bipro.map_seq_map]
  congr 1
  funext s
  split <;> simp

theorem map_event (f : AF C D) (X : S → C) (p : S → Perm I) (i j : I) :
    f.map (event X p i j) ≫ₐ (f.biproIso X).hom =
      (f.biproIso X).hom ≫ₐ event (fun s => f (X s)) p i j := by
  unfold event
  rw [AF.biproIso_natural]
  congr 2
  funext s
  split <;> simp

variable [Abel C] [Abel D] {X Y : S → C} {J : Type*} [Finite J]

theorem wire_natural (a : ∀ s, Mor (X s) (Y s)) (g : S → Perm J) :
    (wire X g).hom ≫ₐ bipro.map (fun _ => bipro.map a) =
      bipro.map (fun _ => bipro.map a) ≫ₐ (wire Y g).hom := by
  apply bipro.ext
  intro j i
  rw [entry_seq_map, entry_map_seq, wire_entry, wire_entry, event_natural]

def wireIso (f : AF C D) (X : S → C) (J : Type*) [Finite J] :
    IsoA (f (copies J (bipro X))) (copies J (bipro fun s => f (X s))) :=
  (f.biproIso (fun _ : J => bipro X)).trans (bipro.iso fun _ => f.biproIso X)

theorem map_wire (f : AF C D) (X : S → C) (g : S → Perm J) :
    (f.iso (wire X g)).trans (wireIso f X J) =
      (wireIso f X J).trans (wire (fun s => f (X s)) g) := by
  apply IsoA.ext
  unfold wireIso
  simp only [IsoA.trans_hom, AF.iso_hom, bipro.iso_hom]
  rw [Mor.seq_assoc]
  symm
  apply (f.biproIso _).hom_seq_eq_iff.mpr
  symm
  rw [← Mor.seq_assoc, ← Mor.seq_assoc]
  rw [Mor.seq_assoc (f.biproIso _).inv]
  apply bipro.ext
  intro j i
  rw [entry_seq_map, entry_map_seq, AF.biproIso_entry, wire_entry, wire_entry, map_event]

variable [Measured C] [LengthComplete C] [Measured D] [LengthComplete D]

theorem diag_score {U V : C} (e : IsoA U V) (F : Score (Sb U)) :
    (e.score F).diag J = (bipro.iso fun _ => e).score (F.diag J) :=
  Score.ext (funext fun _ => (bipro.push_prodPi _ _).symm)

variable (F : Score (Sb (bipro X)))

theorem diag_biproScore {f : AF C D} {r : ℝ} (h : f.Scales r) :
    (h.biproScore F).diag J = (wireIso f X J).score (h.score (F.diag J)) := by
  rw [h.biproScore_eq, diag_score, wireIso, IsoA.trans_score]
  congr 1
  exact Score.ext (funext fun _ => (f.sub_prodPi _).symm)

omit [Measured C] [LengthComplete C] in
theorem event_iso_push (e : ∀ s, IsoA (X s) (Y s)) (p : S → Perm I) (i j : I)
    (U : Sb (bipro X)) :
    (event Y p i j).push ((bipro.iso e).sub U) =
      (bipro.iso e).sub ((event X p i j).push U) := by
  change (event Y p i j).push ((bipro.iso e).hom.push U) = (bipro.iso e).hom.push _
  rw [← Mor.seq_push, ← Mor.seq_push, iso_hom, event_natural]

omit [LengthComplete C] [LengthComplete D] in
theorem event_bipro_push {f : AF C D} {r : ℝ} (h : f.Scales r)
    (p : S → Perm I) (i j : I) (U : Sb (bipro X)) :
    (event (fun s => f (X s)) p i j).push (h.biproRankHom X U) =
      h.biproRankHom X ((event X p i j).push U) := by
  change (event _ p i j).push ((f.biproIso X).hom.push (f.sub U)) =
    (f.biproIso X).hom.push (f.sub _)
  rw [h.exact.sub_push, ← Mor.seq_push, ← Mor.seq_push, map_event]

theorem EventLoss.iso {F : Score (Sb (bipro X))} {p : S → Perm I} {L : ℝ}
    (hL : EventLoss F p L) (e : ∀ s, IsoA (X s) (Y s)) :
    EventLoss ((bipro.iso e).score F) p L := by
  intro i j t
  rw [Mor.sends_iff_push, IsoA.ge_score, IsoA.ge_score, event_iso_push]
  exact (bipro.iso e).sub.monotone (Mor.sends_iff_push.mp (hL i j t))

theorem EventLoss.biproScore {F : Score (Sb (bipro X))} {p : S → Perm I} {L : ℝ}
    (hL : EventLoss F p L) {f : AF C D} {r : ℝ} (h : f.Scales r) :
    EventLoss (h.biproScore F) p L := by
  intro i j t
  rw [Mor.sends_iff_push, h.ge_biproScore, h.ge_biproScore, event_bipro_push]
  exact (h.biproRankHom X).monotone (Mor.sends_iff_push.mp (hL i j t))

end OAI.NumberTheory.Langlands.Recording
