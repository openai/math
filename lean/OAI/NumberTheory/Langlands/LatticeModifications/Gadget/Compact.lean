module

public import Mathlib.Data.Finset.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Gadget
public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Star
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Compact passive representative

A cut in a wire of rank at most one always admits a passive representative
(after a rank-one battery) **from a wire of rank one**.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands

open Palet
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {Y : N}
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
  {G : Gadget N C}

private theorem size_sub_eq {U V : G.c.Cut Y} (h : U ≤ V) :
    gap V U = G.c.size V - G.c.size U := by
  rw [gap_eq,sup_eq_left.mpr h]
  rfl

private theorem rectangle_cover {X : N} (U : G.c.Cut X) (S : G.c.Cut Y)
    (hx : G.c.rank X = 1) (hy : G.c.rank Y ≤ 1) :
    G.c.size S ≤ G.c.size (⊤ : G.c.Cut X) - G.c.size U + G.c.size (G.rect U S) := by
  rw [← sub_le_iff_le_add]
  have e : G.c.size (G.rect (⊤ : G.c.Cut X) S) = G.c.size S :=
    ((G.braid S ⊤).size).trans <| by rw [← wr_eq, size_wr,hx,mul_one]
  calc
    _ = G.c.size (G.rect (⊤ : G.c.Cut X) S) - G.c.size (G.rect U S) := by rw [e]
    _ = _ := (size_sub_eq <| G.rect_mono le_top le_rfl).symm
    _ ≤ gap ⊤ U * _ := G.gap_left ..
    _ ≤ gap ⊤ U := mul_le_of_le_one_right (gap_nonneg ..) hy
    _ = _ := size_sub_eq le_top

private theorem tensor_r {X Z : N} {f : Mor X Z} (Y : N) (hf : f.IsIso) :
    (f ▷ₐ Y).IsIso :=
  (tRight Y).map_isIso hf

private theorem tensor_l {X Z : N} {f : Mor X Z} (Y : N) (hf : f.IsIso) :
    (Y ◁ₐ f).IsIso :=
  (tLeft Y).map_isIso hf

private theorem swim_iso {X Z : N} {f : Mor (X ⊗ₒ Y) Z}
    (hf : f.IsIso) (E F : N) :
    (swim f E F).IsIso := by
  apply (tAssoc ..).hom_isIso.seq
  unfold plug
  exact Mor.IsIso.seq
    (tensor_l _ ((tAssoc ..).inv_isIso.seq ((tensor_r _ (tBraid ..).hom_isIso).seq
      (tAssoc ..).hom_isIso)))
    ((tAssoc ..).inv_isIso.seq (tensor_r _ hf))

private theorem star_cost {F : N} {S : G.c.Cut (Y ⊗ₒ F)} {x : Spigot Y}
    (hx : G.Star F S x) (hy : G.c.rank Y ≤ 1) :
    G.c.size S ≤ G.c.size (G.c.map x.val ⊤) := by
  have p : plug x.val (tLUnit Y).hom = (tLUnit _).hom ≫ₐ x.val := by
    unfold plug
    strings
  suffices G.c.size S ≤ G.c.fee x ⊤ (tLUnit Y).hom ⊥ by
    rwa [fee,p,wr_top,wr_bot,cost,Palet.map_seq,G.c.map_top (tLUnit _).hom_isIso,
      sup_bot_eq,size_bot,sub_zero] at this
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨E,U,-,heq,h⟩ := hx.sharp ⊤ (tLUnit Y).hom ⊥ he
  apply le_trans _ h
  rw [ticket,wr_bot,cost,sup_bot_eq,size_bot,sub_zero,
    G.c.map_size_iso (swim_iso (tLUnit _).hom_isIso ..)]
  have rank : G.c.rank (tUnit N ⊗ₒ E) = 1 := by
    rw [G.c.isRank.tensor,G.c.unit_rank,heq,one_mul]
  have r := rectangle_cover U S rank
    (by rw [G.c.isRank.tensor,hx.floats.rank,mul_one]; exact hy)
  rw [size_top,rank] at r
  rw [size_top,G.c.unit_rank]
  exact r

private theorem star_surj {F : N} (A : G.c.Cut Y) {x : Spigot Y}
    (hx : G.Star F (G.c.wr A F) x) (hy : G.c.rank Y ≤ 1) :
    G.c.map x.val ⊤ = G.c.wr A x.carrier := by
  obtain ⟨D,-,e,h⟩ := hx.witness
  have m := (G.c.wl_wr A e.hom_isIso).seq (G.c.assoc_wr_wr A F D).inv
  rw [Palet.map_seq,←m.eq,G.c.map_iso_le m.iso] at h
  apply G.c.size_eq h
  refine le_antisymm (G.c.size_mono h) ?_
  have eq : G.c.size (G.c.wr A x.carrier) = G.c.size (G.c.wr A F) := by
    rw [size_wr,size_wr,hx.rank,hx.floats.rank]
  exact eq.le.trans (star_cost hx hy)

/-- Each cut on a wire of rank at most one has a through-battery
passive cover of unit input rank. -/
public theorem Ready.compact [SemiRotorKit.{0,0}] (h : G.Ready)
    (hy : G.c.rank Y ≤ 1) (A : G.c.Cut Y) :
    ∃ E, G.c.rank E = 1 ∧ ∃ f : Mor E (Y ⊗ₒ E), G.c.map f ⊤ = G.c.wr A E := by
  obtain ⟨x,hx⟩ := h.exists_star (floats_unit _) (G.c.wr A _)
  exact ⟨x.carrier,hx.rank,x.val,star_surj A hx hy⟩

/-- Simultaneous compact covers on a right battery at target spectator rank `r`.
Only need that the batteried rank doesn't exceed one. -/
public theorem Ready.compact_battery [SemiRotorKit.{0,0}] (h : G.Ready)
    {r : ℝ} (hr : 0 < r) (hy : G.c.rank Y * r ≤ 1)
    {ι : Type*} (U : ι → G.c.Cut Y) (s : Finset ι) :
    ∃ B, G.c.rank B = r ∧ ∀ i ∈ s, ∃ E, G.c.rank E = 1 ∧
      ∃ f : Mor E (Y ⊗ₒ B), G.c.map f ⊤ = G.c.wr (U i) B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨B,hB⟩ := h.ranks r hr
    exact ⟨B,hB,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨B,hB,hU⟩ := ih
    obtain ⟨D,hD,g,hg⟩ := h.compact
      (by rw [G.c.isRank.tensor,hB]; exact hy) (G.c.wr (U a) B)
    refine ⟨B ⊗ₒ D, by rw [G.c.isRank.tensor,hB,hD,mul_one],fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · refine ⟨D,hD,g ≫ₐ (tAssoc ..).hom,?_⟩
      rw [Palet.map_seq,hg,(G.c.assoc_wr_wr ..).eq]
    · obtain ⟨E,hE,f,hf⟩ := hU i hi
      refine ⟨E ⊗ₒ D,by rw [G.c.isRank.tensor,hE,hD,mul_one],f ▷ₐ D ≫ₐ (tAssoc ..).hom,?_⟩
      rw [Palet.map_seq,← wr_top,map_wr,hf,(G.c.assoc_wr_wr ..).eq]

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
