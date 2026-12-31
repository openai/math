module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.View.Lane
public import OAI.NumberTheory.Langlands.Panel.EvalAPI
public import OAI.NumberTheory.Langlands.SplitGate

import OAI.NumberTheory.Langlands.Panel.PanelBasic

/-!
# Page readings and gates along lanes

Precise compatibility for cuts in a single panel.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Panel

variable {Ω : Type} {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
variable (P : Panel Ω C D) {o o' : C}

open scoped Ac

theorem push_sub_slice (f : Mor o' o) (A : Sb o') (z) (t) :
    (P.J.map f).push (P.J.sub A ⊓ P.slice o' z t) =
      (P.J.map f).push (P.J.sub A) ⊓ P.slice o z t := by
  rw [← A.range_incl, P.exactJ.sub_range, inf_comm, ← P.push_slice,
    ← Mor.seq_push, ← Mor.range_seq, ← P.J.map_seq, P.push_slice, inf_comm]

end OAI.NumberTheory.Langlands.Panel

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight.View.Lane

variable {Ω : Type} {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
variable {X S : GradeSys} {G : Type} {H : ℝ} {M : Signals Ω X} {B : Shares.{0}}
variable {P : Panel Ω C D} {o : C}
variable {L : Lens X S G H} {w : PosReal}
variable {V : View P M L w o} {m : Line G H B} {T : Layout o B}
variable (h : V.Lane m T) (ho : 0 < len C o)


include h ho

private theorem assemble_le_iff {f : Mor T.obj o} (hf : T.pack = f.asRel)
    {x : B.Power (X.win w)} {a} :
    V.showCut ((L.patch m).assemble w x) ≤ a ↔
      ∀ j, (P.J.map f).push ((P.J.splitMap T.split).block j) ⊓
        V.showCut (L.plain.copy w (x j).val) ≤ a := by
  rw [h.show_assemble ho hf, Mor.push_le_iff, Split.mix_le_iff]
  apply forall_congr'
  intro j
  rw [inf_comm, ← Mor.push_le_iff, Mor.push_inf_pull]

theorem show_assemble_slice [LengthComplete C] [LengthComplete D] [Finite Ω] [Nonempty Ω]
    [Panel.EvalAPI] {x : B.Power (X.win w)} {z : B → BookPoint Ω} {t}
    (hx : ∀ j, M.mark (z j) t w (x j).val) :
    V.showCut ((L.patch m).assemble w x) =
      (P.J.relMap T.pack).push ((P.mix T.split z).ge t) := by
  obtain ⟨f, hf⟩ := h.graph
  apply eq_of_forall_ge_iff
  intro a
  rw [h.assemble_le_iff ho hf, P.evalSpec.mix_ge, hf, AF.relMap_asRel, RelA.asRel_push,
    Mor.push_le_iff, iSup_le_iff]
  apply forall_congr'
  intro j
  rw [← Mor.push_le_iff, P.push_sub_slice, V.slice (hx j), P.exactJ.sub_block]

-- A cap element is represented in its marker block as well as
-- coming from the plain copy. Undo the gate in both presentations.
-- The resulting element witnesses membership in the turn image.
private theorem turn_le {x y : B.Power (X.win w)} (e : B → Equiv.Perm Ω)
    (hxy : ∀ j, V.showCut (L.plain.copy w (y j).val) =
      ((P.gate (e j)).app o).hom.push (V.showCut (L.plain.copy w (x j).val))) :
    V.showCut ((L.patch m).assemble w y) ≤
      (P.turnRel T e).push (V.showCut ((L.patch m).assemble w x)) := by
  obtain ⟨f, hf⟩ := h.graph
  have hsrc := (h.assemble_le_iff ho hf (x := x)).mp le_rfl
  rw [h.assemble_le_iff ho hf]
  intro j
  rw [hxy, Panel.turnRel, hf, AF.relMap_asRel]
  rintro _ ⟨⟨a', ha', rfl⟩, b, hb, hb'⟩
  let G := P.splitGate T.split e
  let a := G.inv a'
  have ha := (P.splitGate_blockwise T.split e).inv.block j ha'
  have haa' : G.hom a = a' := G.inv_hom_apply _
  have hab : (P.J.map f) a = b := by
    apply ((P.gate (e j)).app o).hom_monic
    rw [hb', ← Mor.seq_apply, (P.gate _).natural f, Mor.seq_apply,
      ← P.splitGate_apply T.split e j ha, haa']
  exact ⟨b, hsrc j ⟨⟨a, ha, hab⟩, hb⟩, a, hab, a', haa', rfl⟩

/-- Under independent marker gates, cuts are transported in both directions
through the associated turning relations. -/
theorem turn_assemble (e : B → Equiv.Perm Ω) {x y : B.Power (X.win w)}
    (hy : ∀ j, (y j).val = M.pull (e j) w (x j).val) :
    V.showCut ((L.patch m).assemble w y) ≤
        (P.turnRel T e).push (V.showCut ((L.patch m).assemble w x)) ∧
    V.showCut ((L.patch m).assemble w x) ≤
        (P.turnRel T e⁻¹).push (V.showCut ((L.patch m).assemble w y)) := by
  refine ⟨h.turn_le ho _ (fun j => ?_), h.turn_le ho _ (fun j => ?_)⟩
  · rw [hy, V.gate]
  · rw [hy, V.gate, Pi.inv_apply, ← Mor.seq_push, ← P.laws.gate_mul,
      mul_inv_cancel, P.laws.gate_one, Mor.aid_push]

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight.View.Lane
