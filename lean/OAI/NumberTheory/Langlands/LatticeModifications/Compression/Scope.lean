module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Offset
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Ledger
import OAI.NumberTheory.Langlands.EN.HeatOps

/-!
# Detector construction on a Placement

The scope piece reads at target precision. Its cold complement exposes,
in particular, the latent coordinates (seed Λ and peeler's letter Q).
It earns target price up to finite errors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {M : Lab finiteKit}
  {D : ALab finiteKit} {p : PatchKit ι B M}

namespace PatchKit

variable (p : PatchKit ι B M)

def coarse : Box ι := fun _ => ⟨p.cell.bins, p.l⟩

def cut : p.coarse.Cut p.box := fun i => {
  tiles := 1
  offsets := p.dq * p.b.k
  bins := by rw [mul_one]; rfl
  depth := by
    change p.dq * _ = p.l * _
    ac_rfl
}

lemma boxes : p.coarse.Good (p.l.val : ℝ)⁻¹ ∧ p.box.Good (p.l.val : ℝ)⁻¹ := by
  have fac (n : ℕ+) (hn : p.l ≤ n) : 1 ≤ (p.l.val : ℝ)⁻¹ * n.val := by
    rw [le_inv_mul_iff₀ (by positivity), mul_one]
    exact_mod_cast hn
  have bins : p.l ≤ p.cell.bins := p.le.trans (Nat.le_of_dvd p.cell.bins.pos (dvd_mul_right _ _))
  exact ⟨fun _ => ⟨fac _ bins, fac _ le_rfl⟩, fun _ =>
    ⟨fac _ bins, fac _ (Nat.le_of_dvd p.cell.depth.pos p.depth_dvd)⟩⟩

end PatchKit

namespace Backdrop

variable (a : Backdrop p D)

/-- Target code kept in the detector. -/
abbrev Top := a.o.C.lab.prod (Offset.keeps p.cut.levels)

/-- Coarser target index of MS p's. -/
abbrev Index := a.o.C × p.box.Bin

lemma top_log :
    Real.log (Nat.card a.Top) =
      Real.log (Nat.card a.Index) + Nat.card ι * Real.log p.l.val := by
  change Real.log (Nat.card (a.o.C × _)) = _
  unfold Index
  rw [Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul, Real.log_mul, Offset.keeps_log _ (n := p.l) (fun _ => rfl),
    Box.log_card_bin, add_assoc]
  all_goals exact_mod_cast Nat.card_pos.ne'

lemma size [Subsingleton B] : Real.log (Nat.card a.Top) ≤ p.b.L ^ 8 := by
  have le : Nat.card (Offset.keeps p.cut.levels) ≤ Nat.card p.box.Noise := by
    refine (Nat.card_le_card_of_injective
      (fun v => p.cut.levels.e.symm (v.2, v.1, Classical.ofNonempty)) ?_)
    intro v v' h
    have := p.cut.levels.e.symm.injective h
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj this).2).1 (Prod.mk.inj this).1
  have big : p.S ^ 5 ≤ p.b.L ^ 8 :=
    (pow_le_pow_left₀ (by linarith [p.msg.size]) p.size 5).trans
      (pow_le_pow_right₀ p.b.one (by decide))
  refine (Real.log_le_log (by exact_mod_cast Nat.card_pos) ?_).trans (a.log_card.trans big)
  exact_mod_cast show Nat.card (a.o.C × _) ≤ Nat.card (_ × _) by rw [Nat.card_prod, Nat.card_prod]; gcongr

namespace Placement

open Lab

variable {a} {Λ : Lab finiteKit} {c : a.Cast Λ} (t : Placement c)

def scope : Piece (M.prod t.P) a.Top :=
  ⟨t.panel.U.prod p.cut.levels.offset, t.panel.e.trans
    (((Gate.refl _).prod (Offset.head p.cut.levels t.panel.U).coord).trans
      (Gate.assoc ..).symm)⟩

lemma exposed (v) :
    (t.scope.compl v).1 = ((t.e v).1.2, (t.e v).2) := rfl

lemma plain (ho : p.m.smooth = none) : t.panel.smooth = none := by
  change pullSmooth _ p.m.smooth = _
  rw [ho]
  rfl

variable [Subsingleton B]

include t in
lemma count :
    |Real.log (Nat.card a.Index) - volumeTerm p.m a.J.J0| ≤ p.b.L ^ 2 * (2 * p.b.δ) := by
  have := a.pm.mark.lattice0
  rw [Index, Nat.card_prod, Nat.cast_mul, Real.log_mul, a.model.card, Box.log_card_bin]
  · rw [Mark.push_J0]
    exact t.accurate.side_count a.J.J0 (by rw [← Mark.push_J0]; exact a.model.le)
  all_goals exact_mod_cast Nat.card_pos.ne'

variable [RealAPI] [ThermalAPI] [ReadAPI] [ReadingComparisonResults] [StructuralAPI]
  {H : Geo finiteKit} {w T : ℝ} {x : State H D.lab} {d : ℕ}

lemma stake (ho : p.m.smooth = none) (dim : Nat.card ι ≤ d)
    (g : Good H w) (cap : Caps D x 0 T) :
    calLen w p.m a.J T x - (Price.error p.b + Offset.error d p.l.val) * T * w ≤
      (coolDir H t.scope).busemann 0 (compress p.m a.J T x ⊗ₑ 0) := by
  have head : -Offset.error d p.l.val * T * w ≤
      entropy t.scope.compl (t.panel.target a.mark T x) := by
    let q : Piece (t.panel.b.noise.lab.prod t.panel.U) _ := (Offset.head p.cut.levels t.panel.U).compl
    have eq v : t.scope.compl (t.panel.e.symm v) = q v.2 := by
      change q (t.panel.e (t.panel.e.symm v)).2 = _
      rw [Gate.apply_symm_apply]
    rw [Panel.target, entropy_push_of _ (q.comp (.snd ..)), entropy_comp_snd, t.plain ho]
    · exact Offset.lower p.cut (fun _ => rfl) p.boxes.1 p.boxes.2 dim g cap.le _
    · intro u v;rw [eq, eq]; rfl
  linear_combination (abs_le.mp (t.price g cap t.scope a.size)).1 + head

end Placement
end Backdrop
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
