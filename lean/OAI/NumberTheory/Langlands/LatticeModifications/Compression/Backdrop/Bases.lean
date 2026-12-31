module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Backdrop.Arena
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Corners
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Reach
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic
import OAI.NumberTheory.Langlands.FinLaw.Uniform

/-!
# Locating the message from a competitor cell
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {M : Lab finiteKit}
  {D : ALab finiteKit} {p : PatchKit ι B M}

variable {σ : ℝ}

namespace Backdrop
namespace Arena

variable {a : Backdrop p D} (s : Arena a)

def rep (j : s.R) : G ι B :=
  a.covers.toValid.rep (s.e.symm (j, Classical.ofNonempty))

lemma rep_mem (j) : s.rep j ∈ p.box.outer p.σ B :=
  a.covers.rep_mem _

lemma rep_coord (j) : (s.e (a.o.q (s.rep j))).1 = j := by
  simp [rep]

/-- Base of cell, aligned. -/
def markBase (i : p.box.Noise) (j : s.cells) :=
  s.rep j.2 - p.node (p.corner j.1 + i)

/-- Base in physical coordinates. -/
def base (i : p.box.Noise) (j : s.cells) :=
  a.A'.symm (s.markBase i j)

private lemma mesh (i : p.box.Noise) (j : s.cells) :
    s.markBase i j + p.node i ∈ grid p.σ B := by
  rw [markBase, sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
  exact sub_mem (grid_le (p.box.side_mem _) (s.rep_mem j.2)) (p.corner_mesh _ _)

private lemma split (i : p.box.Noise) (j k : s.cells)
    (eq : s.markBase i j - s.markBase i k ∈ a.mark.J) : j = k := by
  let n (v : s.cells) := p.corner v.1 + i
  have r : s.rep j.2 - s.rep k.2 - (p.node (n j) - p.node (n k)) ∈ a.mark.J := by
    rw [sub_sub_sub_comm]
    exact eq
  have nk : n j = n k := by
    refine (p.box.trans_node p.pos (B := B)).inj (Cong.of_mem ?_)
    have h := sub_mem (sub_mem (s.rep_mem j.2) (s.rep_mem k.2)) (a.le r)
    rw [sub_sub_cancel] at h
    exact h
  rw [nk, sub_self, sub_zero] at r
  have e := (s.ok.residue_q a.covers (s.rep_mem _) (s.rep_mem _)).mpr (Cong.of_mem r)
  rw [rep_coord, rep_coord] at e
  refine Prod.ext ?_ e
  rw [← p.bin_corner j.1, ← p.bin_corner k.1, add_right_cancel nk]

lemma space [Subsingleton B] (h : p.Round σ) (i : p.box.Noise) (j k : s.cells)
    (close : Reach a.J.J (σ / 4) (s.base i j) (s.base i k)) : j = k := by
  obtain ⟨z, hz, zn⟩ := close
  have mem : a.A' z ∈ a.mark.J := (ML.move_mem_push ..).mpr hz
  let d := s.markBase i j - s.markBase i k - a.A' z
  have small : ‖d.1‖ < σ := by
    have eq : a.A' (s.base i j - s.base i k - z) = d := by
      simp [d, base]
    rw [← eq]
    apply (a.upper h _).trans_lt
    change ‖(s.base i j - s.base i k - z).1‖ ≤ _ at zn
    linarith [h.pos]
  have g : d ∈ grid p.σ B := by
    have r := sub_mem (s.mesh i j) (s.mesh i k)
    rw [add_sub_add_right_eq_sub] at r
    exact sub_mem r (grid_le (p.box.side_mem _) (a.le mem))
  have eq : d = 0 := by
    refine Prod.ext (funext fun l => ?_) (Subsingleton.elim ..)
    apply tick_zero ((mem_grid_iff.mp g) l)
    rw [h.scale]
    exact (norm_le_pi_norm _ _).trans_lt small
  apply s.split i j k
  rw [sub_eq_zero.mp eq]
  exact mem

end Arena

variable {a : Backdrop p D} {Λ : Lab finiteKit} {c : a.Cast Λ}

namespace Placement
variable (t : Placement c)
open FinLaw

abbrev key (v : M.prod t.P) : p.box.Noise := t.panel.k v

def risk (v : M.prod t.P) :=
  ‖scaled p.σ ((t.snapshot.corrected v).1 - (a.A' (p.m.m v.1)).1)‖ +
    p.edgeRisk (t.key v)

lemma risk_pos v : 0 ≤ t.risk v :=
  add_nonneg (norm_nonneg _) (p.edge_pos _)

lemma key_law : (unif _).map t.key = unif _ := by
  have h := map_unif_equiv t.panel.e.toEquiv
  change (unif _).map (Prod.fst ∘ Prod.snd ∘ t.panel.e.toEquiv) =
    unif t.panel.b.Noise
  rw [map_comp, map_comp, h]
  change ((unif (a.o.C × (p.box.Noise × t.panel.U))).map Prod.snd).map Prod.fst = _
  rw [map_unif_snd, map_unif_fst]
  rfl

lemma risk_small :
    (unif _).expect t.risk ≤ 3 * p.b.δ + p.b.L * p.b.δ := by
  unfold risk
  rw [expect_add, ← expect_map (unif _) t.key p.edgeRisk, t.key_law]
  exact add_le_add t.close p.edge_spec

end Placement

namespace Arena

lemma locate (s : Arena a) (t : Placement c)
    (h : p.Round σ) (i : p.box.Noise)
    {v : M.prod t.P} (ok : t.risk v < 1) :
    Reach a.J.J (4 * σ) (p.m.m v.1) (s.base i (s.cell t i v)) := by
  let z := p.m.m v.1
  let k := t.key v
  let y := t.snapshot.corrected v
  let j := s.cell t i v
  have addr : p.box.Address p.σ a.o y (t.panel.c v) k := t.valid.addr v
  have r : y + p.node k - s.rep j.2 ∈ a.mark.J :=
    ((s.ok.residue_q a.covers addr.mem (s.rep_mem _)).mp
      (by rw [s.rep_coord]; erw [addr.eq]; rfl)).mem
  let k' := p.corner j.1 + i
  let w := a.A'.symm (y + p.node k - s.rep j.2)
  have eq : a.A' (z - s.base i j - w) =
      (a.A' z - y) - (p.node k - p.node k') := by
    simp only [w, base, map_sub, AddEquiv.apply_symm_apply]
    change a.A' z - (s.rep j.2 - p.node k') - _ = _
    abel
  refine ⟨w, (ML.mem_push _ _).mp r, ?_⟩
  change ‖(z - s.base i j - w).1‖ ≤ _
  apply (a.lower h _).trans
  rw [eq, Prod.fst_sub]
  change ‖scaled p.σ (y.1 - (a.A' z).1)‖ + p.edgeRisk k < 1 at ok
  have sq : ‖(a.A' z - y).1‖ ≤ σ := by
    rw [Prod.fst_sub, norm_sub_rev]
    rw [h.norm] at ok
    exact (div_le_one h.pos).mp (by linarith [p.edge_pos k])
  have cl : p.ClearOfEdge k := p.clear
    (lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) ok)
  have kq : ‖(p.node k - p.node k').1‖ ≤ σ := h.point (p.shifted_between k i cl)
  linarith [norm_sub_le (a.A' z - y).1 (p.node k - p.node k').1]

end Arena
end Backdrop
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
