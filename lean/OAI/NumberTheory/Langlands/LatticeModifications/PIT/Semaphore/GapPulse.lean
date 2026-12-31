module
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cablecut

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spat
public import OAI.NumberTheory.Langlands.CubeGap

/-!
# Layers of a unary motion
Costs reduce to mono gap and epi gap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Cube
open scoped Ac

namespace Semaphore

def red : Vtx 1 := fun _ => false
def blue : Vtx 1 := fun _ => true

theorem red_zero : level red = 0 := by simp [level,red]
theorem blue_one : level blue = 1 := by simp [level,blue]
theorem step : Step red blue 0 :=
  ⟨rfl,rfl,fun _ h => (h (Subsingleton.elim ..)).elim⟩

private theorem inj {u v : Vtx 1} (h : level u = level v) : u = v := by
  funext i
  have : i = 0 := Subsingleton.elim ..
  subst i
  rw [level,level, Fin.sum_univ_one,Fin.sum_univ_one] at h
  cases a : u 0 <;> cases b : v 0 <;> simp_all

variable {B : Bench} {p : Lamp B}
    (X : Vtx 1 → p.C) (e : ∀ s t, Edge s t → Mor (X s) (X t))
    (S T : ∀ s, Sb (X s))

private abbrev proj {k} (j : Layer 1 k) :=
  bipro.proj (fun j : Layer 1 k => X j) j

local instance (k) : Subsingleton (Layer 1 k) :=
  ⟨fun j k => Subtype.ext (inj (j.2.trans k.2.symm))⟩

private theorem proj_monic {k} (j : Layer 1 k) : (proj X j).Monic :=
  (bipro.singleton (fun j : Layer 1 k => X j) j).hom_monic

private abbrev R : Layer 1 0 := ⟨red,red_zero⟩
private abbrev S' : Layer 1 1 := ⟨blue,blue_one⟩

private theorem slide :
    proj X R ≫ₐ e _ _ step.edge = diff X e 0 ≫ₐ proj X S' := by
  let iso := bipro.singleton (fun j : Layer 1 0 => X j) R
  apply iso.inv_isIso.cancel_left.mp
  change iso.inv ≫ₐ iso.hom ≫ₐ _ = bipro.entry (diff X e 0) S' R
  rw [IsoA.inv_hom_seq, entry_diff, inc_edge step.edge, step.sign]
  simp [parity]

private theorem cut {k} (j : Layer 1 k) : (proj X j).push (layerCut X S k) = S j :=
  Sb.push_proj_prodPi ..

theorem stop_gap :
    p.ν (Cube.gap X e S T 0) ≤
      p.gap (S red ⊓ (e _ _ step.edge).pull (T blue)) (T red) := by
  change p.gap (demand ..) (layerCut X T 0) ≤ _
  rw [← p.gap_push_monic (proj_monic X R),cut]
  refine p.gap_mono (le_inf ?_ ?_) _
  · rw [show S red = _ from (cut X S R).symm]
    exact Mor.push_mono _ inf_le_left
  · rw [← Mor.push_le_iff,← Mor.seq_push,slide,Mor.seq_push,
      show T blue = _ from (cut X T S').symm]
    exact Mor.push_mono _ (Mor.push_le_iff.mpr inf_le_right)

theorem go_gap :
    p.ν (Cube.gap X e S T 1) ≤
      p.gap (S blue) (T blue ⊔ (e _ _ step.edge).push (S red)) := by
  change p.gap (demand ..) (layerCut X T 1 ⊔ _) ≤ _
  rw [← p.gap_push_monic (proj_monic X S'),Mor.push_sup,cut, ← Mor.seq_push, ← slide,
    Mor.seq_push,cut, show S blue = _ from (cut X S S').symm]
  exact p.gap_mono (Mor.push_mono _ inf_le_left) _

theorem quiet_gap (k) : p.ν (Cube.gap X e S T (k+2)) = 0 := by
  apply p.gap_low
  refine le_sup_of_le_left ?_
  let c := Cable.bp (fun j : Layer 1 (k+2) => X j)
  change _ ≤ Sb.prodPi _
  rw [← Cable.cut_bp]
  refine c.le_cut.mpr fun j => False.elim ?_
  have := level_add_codim j.val
  rw [j.2] at this
  omega

end Semaphore

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
