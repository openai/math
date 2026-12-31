module

public import OAI.NumberTheory.Langlands.Recording.RecordNear
public import OAI.NumberTheory.Langlands.RereadGrid
import OAI.NumberTheory.Langlands.WidthTransport
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-! # Rereading by sectors on both sides of the grade -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Record

open CategoryTheory.Langlands

open scoped Ac
open bipro

attribute [local instance_reducible] target

variable {C : Ac.{0}} [Tensor C] [Abel C] {I S L R : Type}
  [Fintype I] [Finite S] [Finite L] [LinearOrder L] [Fintype R]
  (X : S → C) (p : S → Equiv.Perm I) {A : Room I C} {P : A.PairLayers L}
  (r : Label S I L R) (e : Room.Splitting P)

def grid : IsoA (bipro (fun s => X s ⊗ₒ A.slot)) (bipro (stack X p P r)) :=
  ((tRight A.slot).biproIso X).symm.trans (coords X p r e)

variable {X}
  [Measured C] [TensorMeasured C] [LengthComplete C]
  (o : LinearOrder S)

omit [TensorMeasured C] in
lemma grid_direct [LinearOrder R] {r : Label S I L R} (hr : Ordered r)
    (G : ∀ z, Score (Sb (bipro (out X p P r z)))) :
    (grid X p r e).reread o (Score.direct G) =
      Score.direct (fun z => (G z).reread (hr.order o z)) := by
  let := hr.order o
  refine IsoA.reread_direct o (grid X p r e) (fun _ a => a.1.1) (fun _ _ _ h => h)
    (fun _ a => _ ◁ₐ slotProj p e a.1.1 a.1.2) (fun z a => ?_) _
  erw [grid, IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc, coords_hom_proj,
    ← wr_seq_wl, AF.biproIso_inv_proj_seq (tRight A.slot) X]
  rfl

lemma coords_direct (F : ∀ s, Score (Sb (X s))) :
    (coords X p r e).score ((Score.direct F).cylinder A.slot) =
      Score.direct (fun z => Score.direct (fun a : Fiber r z =>
        (F a.1.1).cylinder (page p P a.1.1 a.1.2))) := by
  apply Score.ext
  funext t
  simp only [IsoA.ge_score, Score.ge_direct]
  apply le_antisymm
  · refine Sb.le_prodPi_iff.mpr fun z => Sb.le_prodPi_iff.mpr fun a => ?_
    change Mor.push _ (Mor.push _ (Mor.push _ _)) ≤ _
    rw [← Mor.seq_push, ← Mor.seq_push, coords_hom_proj, ← Mor.sends_iff_push]
    apply Mor.Sends.cylinder
    rw [Mor.sends_iff_push, Score.ge_direct, Sb.push_proj_prodPi]
  · change _ ≤ (coords X p r e).hom.push _
    rw [IsoA.push_eq_pull]
    refine Sb.prodPi_le_iff.mpr fun z => Sb.prodPi_le_iff.mpr fun a => ?_
    erw [← Mor.seq_pull (incl _ z), ← Mor.seq_pull, incl_coords_inv X p r e,
      ← Mor.sends_iff_pull]
    apply Mor.Sends.cylinder
    rw [Mor.sends_iff_pull, Score.ge_direct, Sb.pull_incl_prodPi]

lemma grid_cylinder (F : Score (Sb (bipro X))) :
    (grid X p r e).reread o ((coords X p r e).score (F.cylinder A.slot)) =
      Score.direct (fun z => Score.direct (fun a : Fiber r z =>
        (F.head o a.1.1).cylinder (page p P a.1.1 a.1.2))) := by
  rw [← coords_direct p r e]
  unfold IsoA.reread grid
  have eq : (((tRight A.slot).biproIso X).symm.trans (coords X p r e)).symm =
      (coords X p r e).symm.trans ((tRight A.slot).biproIso X) := rfl
  rw [eq, IsoA.trans_score, IsoA.trans_score, IsoA.symm_score_score]
  let h := tRight_scales A.slot
  change (coords X p r e).score (((tRight A.slot).biproIso X).symm.score
    ((((tRight A.slot).biproIso X).score (h.score F)).reread o)) = _
  rw [← h.biproScore_eq, Score.reread]
  simp only [funext (h.head_biproScore F o), ← h.biproScore_direct]
  rw [h.biproScore_eq, IsoA.symm_score_score]
  rfl

variable [LinearOrder R] {p r}
  (hr : Ordered r)
  {G : ∀ z, Score (Sb (bipro (out X p P r z)))}
  {F : Score (Sb (bipro X))}

lemma grid_nd2 (hf : F.L2) (hg : ∀ z, (G z).L2) :
    (Score.direct (fun z => (G z).reread (hr.order o z))).nd2
      (Score.direct (fun z => Score.direct (fun a : Fiber r z =>
        (F.head o a.1.1).cylinder (page p P a.1.1 a.1.2)))) ≤
      ((coords X p r e).score (F.cylinder A.slot)).nd2 (Score.direct G) := by
  have := (grid X p r e).nd2_reread_le o ((Score.l2_direct G).mpr hg)
    (((coords X p r e).l2_score_iff _).mpr (hf.cylinder _))
  rw [grid_direct _ _ _ hr, grid_cylinder] at this
  exact this.trans (Score.nd2_comm ..).le

end OAI.NumberTheory.Langlands.Recording.Record
