module

public import OAI.NumberTheory.Langlands.CylinderScore
public import OAI.NumberTheory.Langlands.ArrayScore
import OAI.NumberTheory.Langlands.UpperArray

/-! # Amplification by copies -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac
open bipro

variable {C : Ac} [Tensor C] {K : Type} [Finite K] (X : C) {Y : C}

variable (P : BiproData (fun _ : K => Y))

def rack : IsoA (X ⊗ₒ P.obj) (copies K (X ⊗ₒ Y)) :=
  ((tLeft X).mapBipro P).iso

lemma rack_proj (k : K) :
    (rack X P).hom ≫ₐ proj _ k = X ◁ₐ P.proj k :=
  BiproData.iso_hom_proj ..

lemma incl_rack_inv (k : K) :
    incl _ k ≫ₐ (rack X P).inv = X ◁ₐ P.incl k :=
  BiproData.incl_iso_inv ..

def racked (e : IsoA (X ⊗ₒ P.obj) (X ⊗ₒ P.obj)) :=
  (rack X P).symm.trans (e.trans (rack X P))

lemma racked_entry (e : IsoA (X ⊗ₒ P.obj) (X ⊗ₒ P.obj)) (l k : K) :
    entry (racked X P e).hom l k = X ◁ₐ P.incl k ≫ₐ e.hom ≫ₐ X ◁ₐ P.proj l := by
  simp only [racked, entry, IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc, rack_proj]
  rw [← Mor.seq_assoc, incl_rack_inv]

variable [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C] {X} (F : Score (Sb X))

lemma rack_score :
    (rack X P).score (F.cylinder _) = (F.cylinder Y).diag K := by
  apply Score.ext
  funext t
  rw [IsoA.ge_score, Score.ge_diag]
  change (rack X P).hom.push _ = _
  have h : (aid X).Sends (F.ge t) (F.ge t) := by rw [Mor.sends_iff_push, Mor.aid_push]
  apply le_antisymm
  · refine Sb.le_prodPi_iff.mpr fun k => ?_
    rw [← Mor.seq_push, rack_proj]
    exact Mor.sends_iff_push.mp (h.cylinder _)
  · rw [IsoA.push_eq_pull]
    refine Sb.prodPi_le_iff.mpr fun k => ?_
    rw [← Mor.seq_pull, incl_rack_inv]
    exact h.cylinder _

lemma racked_cost (e : IsoA (X ⊗ₒ P.obj) (X ⊗ₒ P.obj)) :
    e.cost (F.cylinder _) (F.cylinder _) =
      (racked X P e).cost ((F.cylinder Y).diag K) ((F.cylinder Y).diag K) := by
  rw [← rack_score P]
  exact IsoA.cost_square _ _ _ _ _ _ (by simp [racked])

lemma rack_upper [Nonempty K] (o : LinearOrder K)
    (e : IsoA (X ⊗ₒ P.obj) (X ⊗ₒ P.obj)) (d : IsoA (X ⊗ₒ Y) (X ⊗ₒ Y))
    (hu : ∀ i j, i < j → X ◁ₐ P.incl i ≫ₐ e.hom ≫ₐ X ◁ₐ P.proj j = 0)
    (hd : ∀ i, X ◁ₐ P.incl i ≫ₐ e.hom ≫ₐ X ◁ₐ P.proj i = d.hom)
    (hf : F.L2) :
    d.cost (F.cylinder _) (F.cylinder _) ≤ e.cost (F.cylinder _) (F.cylinder _) := by
  rw [racked_cost]
  exact d.nd2_le_upper o (racked X P e)
    (fun i j h => (racked_entry ..).trans (hu i j h))
    (fun i => (racked_entry ..).trans (hd i)) (hf.cylinder _) (hf.cylinder _)

end OAI.NumberTheory.Langlands.Recording
