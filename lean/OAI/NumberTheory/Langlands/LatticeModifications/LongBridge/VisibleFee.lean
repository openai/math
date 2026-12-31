module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.FeeExact
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Visible

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Cost of a defect and its actual limit through visible cuts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Pulse Filter
open scoped Topology ENNReal

variable {I : Type} {g : Fog I}

lemma worth_defect (g : Fog I) (i : I) {X : g.C i} (S T : Sb X) :
    worth g i S T = price g i (S.defect T) := by
  unfold worth
  rw [Sb.gap_eq_rk, Length.rk, Mor.range_seq, Sb.range_incl]
  rfl

lemma worth_nonneg (g : Fog I) (i : I) {X : g.C i} (S T : Sb X) :
    0 ≤ worth g i S T := by
  rw [worth_defect]
  exact price_nonneg _ _ _

lemma defect_limit [Serre.Available.{0}] (g : Fog I) {X : ∀ i, g.C i} (S T : ∀ i, Sb (X i))
    {n} (h : AOut g n (fun i => (S i).defect (T i))) :
    Tendsto (fun i => ENNReal.ofReal (worth g i (S i) (T i))) g.U.f
      (𝓝 (fee g ((g.fuse.cut S).defect (g.fuse.cut T)))) := by
  obtain ⟨e⟩ := g.fuse.defect_iso S T
  rw [← fee_iso g e]
  change Tendsto _ _ (𝓝 (fee g (g.F _)))
  rw [fee_F g h]
  simp only [worth_defect]
  exact price_limit _ _

lemma Pulse.out_defect {C : Ac} [Abel C] {X : C} {a : AT (AF.id C) (AF.id C)}
    {n} (S T : Sb X) (h : (beat a n X).range ≤ T) :
    Out a n (S.defect T) := by
  suffices w : Out a n T.quot from w.sub (Sb.incl_monic _)
  apply T.proj_epic.cancel.mp
  rw [Mor.seq_zero, ← Pulse.natural, ← Mor.range_le_ker_iff, Sb.ker_proj]
  exact h

variable [Serre.Available.{0}]

namespace Dial

variable {d : Dial g} {X : ∀ i, g.C i} {T : ∀ i, Sb (X i)}

lemma Valid.worth_limit (hd : d.Valid) (S : ∀ i, Sb (X i)) (t : d.Visible T) :
    Tendsto (fun i => ENNReal.ofReal (worth g i (S i) (T i))) g.U.f
      (𝓝 (fee g ((g.fuse.cut S).defect (g.fuse.cut T)))) := by
  obtain ⟨n,hn⟩ := hd.range_visible t
  refine defect_limit g S T (n := n) ?_
  change ∀ᶠ i in g.U.f, Out (g.p i).τ n ((S i).defect (T i))
  exact hn.mono fun i h => out_defect (S i) (T i) h

end Dial

lemma defect_zero_iff {X : g.world} (S T : Sb X) :
    fee g (S.defect T) = 0 ↔ S ≤ T := by
  have h : fee g (S.defect T) = 0 ↔ g.ν (S.defect T) = 0 :=
    ⟨fun e => le_antisymm ((ν_le_fee _ _).trans e.le) bot_le,
      fun e => fee_zero g ((g.ν_eq_zero _).mp e)⟩
  rw [h, g.ν_eq_zero, ← Fog.le_iff_defect]

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
