module

public import OAI.NumberTheory.Langlands.Recording.Matched
public import OAI.NumberTheory.Langlands.CylinderScore
public import OAI.NumberTheory.Langlands.Recording.Wire
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Paying twice the wiring cost

On slots `(bipro X) ⊗ Y` repeated J times, we use a fixed matrix of
operations on Y, but its indexing depends on the sector via the
permutation g. This costs at most twice the wire cost of g.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac
open Equiv bipro

variable {C : Ac.{0}} [Tensor C] [Abel C] {S J : Type} [Finite S] [Finite J]
    (X : S → C) (Y : C) (g : S → Perm J)

abbrev row (J : Type) (_ : J) := bipro X ⊗ₒ Y

def wx : IsoA (bipro (row X Y J)) (bipro (row X Y J)) :=
  let e := (tRight Y).biproIso (fun _ : J => bipro X)
  e.symm.trans (((wire X g).tensor (.refl Y)).trans e)

lemma wx_proj (j : J) (s : S) :
    (wx X Y g).hom ≫ₐ proj (row X Y J) j ≫ₐ proj X s ▷ₐ Y =
      proj (row X Y J) ((g s).symm j) ≫ₐ proj X s ▷ₐ Y := by
  let f := tRight Y
  let A := fun _ : J => bipro X
  let B := fun i => f (A i)
  change ((f.biproIso A).inv ≫ₐ f.map (wire X g).hom ≫ₐ (f.biproIso A).hom) ≫ₐ
    proj B j ≫ₐ f.map (proj X s) = proj B _ ≫ₐ f.map _
  rw [Mor.seq_assoc, Mor.seq_assoc, AF.biproIso_hom_proj_seq, ← f.map_seq, ← f.map_seq,
    wire_hom_proj, f.map_seq, AF.biproIso_inv_proj_seq]

lemma wx_inv_proj (j : J) (s : S) :
    (wx X Y g).inv ≫ₐ proj (row X Y J) j ≫ₐ proj X s ▷ₐ Y =
      proj (row X Y J) (g s j) ≫ₐ proj X s ▷ₐ Y := by
  rw [← (wx X Y g).hom_isIso.cancel_left,
      IsoA.hom_inv_seq, wx_proj, Equiv.symm_apply_apply]

variable (a : J → J → Mor Y Y)
    (e : IsoA (bipro (row X Y J)) (bipro (row X Y J)))
    (h : ∀ j i, entry e.hom j i = bySector X (fun s => a (g s j) (g s i)))

def flipWire := (wx X Y g).symm.trans (e.trans (wx X Y g))

include h in
lemma flipWire_entry (j i) :
    entry (flipWire X Y g e).hom j i = bipro X ◁ₐ a j i := by
  let := Fintype.ofFinite J
  refine sector_ext_in X (fun s => ?_)
  have eq (k) :
      incl (row X Y J) k ≫ₐ e.hom ≫ₐ proj _ ((g s).symm j) ≫ₐ proj X s ▷ₐ Y =
      proj X s ▷ₐ Y ≫ₐ X s ◁ₐ a j (g s k) := by
    rw [← Mor.seq_assoc e.hom, ← Mor.seq_assoc]
    change entry e.hom ((g s).symm j) k ≫ₐ _ = _
    rw [h, bySector_proj, ← tMap_seq, Equiv.apply_symm_apply, Mor.aid_seq, Mor.seq_aid]
  simp only [entry, flipWire, IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc, wx_proj]
  rw [← Mor.seq_assoc, via]
  simp_rw [eq, Mor.seq_assoc, raₐ% wx_inv_proj]
  rw [Finset.sum_eq_single ((g s).symm i)]
  · rw [Equiv.apply_symm_apply, ← Mor.seq_assoc, incl_proj, Mor.aid_seq]
    simp [← tMap_seq]
  · intro k _ hk
    rw [incl_proj_ne_seq _ (fun he => hk (by rw [he, Equiv.symm_apply_apply]))]
  · simp

variable [Measured C] [TensorMeasured C] [LengthComplete C] (F : Score (Sb (bipro X)))

include h in
lemma flipWire_score :
    (flipWire X Y g e).score ((F.cylinder Y).diag J) = (F.cylinder Y).diag J := by
  apply Score.ext
  funext t
  rw [IsoA.ge_score]
  change Mor.push _ _ = _
  apply eq_of_le_of_rk_ge
  · rw [← Mor.sends_iff_push, Score.ge_diag, sends_iff_entry]
    intro j i
    rw [flipWire_entry X Y g a e h]
    apply Mor.Sends.cylinder
    rw [Mor.sends_iff_push, Mor.aid_push]
  · exact ((len C).sb_push_monic (flipWire X Y g e).hom_monic _).ge

lemma wx_cost (hy : 0 < len C Y) :
    (wx X Y g).cost ((F.cylinder Y).diag J) ((F.cylinder Y).diag J) = wireCost F g := by
  let b := (tRight Y).biproIso (fun _ : J => bipro X)
  have eq : (F.cylinder Y).diag J = b.score ((F.diag J).cylinder Y) := by
    exact (Score.ext (funext fun t => ((tRight Y).sub_prodPi (fun _ : J => F.ge t)).symm))
  rw [eq, ← IsoA.cost_square ((wire X g).tensor (.refl Y)) _ _ _ b b (by simp [wx, b]),
    IsoA.tensor_cost _ _ _ _ hy]
  rfl

public lemma cylinder_wire_cost
    (e : IsoA (copies J (bipro X ⊗ₒ Y)) (copies J (bipro X ⊗ₒ Y)))
    (h : ∀ j i, entry e.hom j i = bySector X (fun s => a (g s j) (g s i)))
    (hy : 0 < len C Y) (hf : F.L2) :
    e.cost ((F.cylinder Y).diag J) ((F.cylinder Y).diag J) ≤ 2 * wireCost F g := by
  let u := flipWire X Y g e
  have eq : e = ((wx X Y g).trans u).trans (wx X Y g).symm := IsoA.ext (by simp [u, flipWire])
  have hG : ((F.cylinder Y).diag J).L2 := (hf.cylinder Y).mapScore _
  rw [eq]
  apply (IsoA.cost_trans _ _ hG hG hG).trans
  apply (add_le_add_left (IsoA.cost_trans _ _ hG hG hG) _).trans
  rw [IsoA.cost_symm, u.cost_eq_zero _ _ (flipWire_score X Y g a e h F), add_zero,
      wx_cost X Y g F hy, two_mul]

end OAI.NumberTheory.Langlands.Recording
