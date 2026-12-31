module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Passing NoGap through an isomorphism or a span of faithful exact functors

No commutativity assumption is needed: NoGap only asks for surjectivity
onto the kernel (containment, not necessarily equality) on each layer.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.NoGap

open Cube
open scoped Ac

variable {C D E : Ac} [Abel C] [Abel D] [Abel E]

private def Covers (A : ℕ → C) (d : (k : ℕ) → Mor (A k) (A (k+1))) :=
  (d 0).ker ≤ ⊥ ∧ ∀ k, (d (k+1)).ker ≤ (d k).range

private lemma covers_map {F : AF C D} (e : F.Exact) (f : F.Faithful)
    (A : ℕ → C) (d : (k : ℕ) → Mor (A k) (A (k+1))) :
    Covers A d ↔ Covers (fun k => F (A k)) (fun k => F.map (d k)) := by
  unfold Covers
  refine and_congr ?_ (forall_congr' fun k => ?_)
  · rw [← f.sub_le_sub, e.sub_ker, F.sub_bot]
  · rw [← f.sub_le_sub, e.sub_ker, e.sub_range]

private lemma covers_iso {A B : ℕ → C}
    {d : (k : ℕ) → Mor (A k) (A (k+1))}
    {d' : (k : ℕ) → Mor (B k) (B (k+1))}
    (i : ∀ k, IsoA (A k) (B k))
    (h : ∀ k, d k ≫ₐ (i (k+1)).hom = (i k).hom ≫ₐ d' k) :
    Covers A d ↔ Covers B d' := by
  have ker (k) : (i k).hom.push (d k).ker = (d' k).ker := by
    rw [← (i k).hom_epic.push_pull (d' k).ker, ← Mor.ker_seq, ← h, Mor.ker_seq,
      (i _).hom_monic.ker, Mor.pull_bot]
  have rng (k) : (i (k+1)).hom.push (d k).range = (d' k).range := by
    rw [← Mor.range_seq, h, Mor.range_seq, (i k).hom_epic.range, Mor.push_top]
  unfold Covers
  refine and_congr ?_ (forall_congr' fun k => ?_)
  · rw [← (i 0).hom_monic.push_le_push, ker, Mor.push_bot]
  · rw [← (i (k+1)).hom_monic.push_le_push, ker, rng]

variable {n : ℕ} {X Y : Vtx n → C}
variable {e : ∀ s t, Edge s t → Mor (X s) (X t)}

private lemma iff_covers : NoGap X e ↔
    Covers (fun k => bipro fun s : Layer n k => X s) (diff X e) := by
  have sp (P : ℕ → Prop) : (∀ k, P k) ↔ P 0 ∧ ∀ k, P (k+1) :=
    ⟨fun h => ⟨h _,fun _ => h _⟩, fun h k => Nat.casesOn (motive:=P) k h.1 h.2⟩
  rw [NoGap, sp]
  simp [Covers, demand, supply, layerCut]

theorem iso_iff
    {d : ∀ s t, Edge s t → Mor (Y s) (Y t)}
    (i : ∀ t, IsoA (X t) (Y t))
    (h : ∀ s t p, e s t p ≫ₐ (i t).hom = (i s).hom ≫ₐ d s t p) :
    NoGap X e ↔ NoGap Y d := by
  rw [iff_covers, iff_covers]
  apply covers_iso (fun k => bipro.iso (fun s : Layer n k => i s))
  intro k
  apply bipro.ext
  intro t s
  rw [bipro.iso_hom, bipro.iso_hom, bipro.entry_seq_map, bipro.entry_map_seq,
      entry_diff, entry_diff]
  unfold inc
  split
  · rename_i p
    change (i t).hom.postHom (_ • e _ _ p) = (i s).hom.preHom (_ • d _ _ p)
    rw [map_zsmul, map_zsmul]
    exact congrArg _ (h _ _ _)
  · simp

theorem map_iff {F : AF C D} (ex : F.Exact) (f : F.Faithful) :
    NoGap (fun s => F (X s)) (fun s t p => F.map (e s t p)) ↔ NoGap X e := by
  rw [iff_covers, iff_covers, covers_map ex f]
  symm
  apply covers_iso (fun k => F.biproIso (fun s : Layer n k => X s))
  intro k
  rw [diff, F.biproIso_matrix, diff]
  congr 2
  funext t s
  unfold inc
  split
  · exact map_zsmul (F.mapHom _ _) _ _
  · simp

theorem clasp_iff {Z : Vtx n → D} {d : ∀ s t, Edge s t → Mor (Z s) (Z t)}
    {F : AF C E} {G : AF D E} (eF : F.Exact) (fF : F.Faithful)
    (eG : G.Exact) (fG : G.Faithful)
    (i : ∀ t, IsoA (F (X t)) (G (Z t)))
    (h : ∀ s t p, F.map (e s t p) ≫ₐ (i t).hom = (i s).hom ≫ₐ G.map (d s t p)) :
    NoGap X e ↔ NoGap Z d := by
  rw [← map_iff eF fF, ← map_iff eG fG]
  exact iso_iff i h

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.NoGap
