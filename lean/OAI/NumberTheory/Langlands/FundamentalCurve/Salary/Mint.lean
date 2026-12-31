module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Plane
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.ReelAPI

/-!
# Receiving the ledger
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open Entangle Reactor Hull Spindle Var ED ED.Code Down _root_.MeasureTheory
open scoped Ac

variable [Division] {M : ModeAlg} {w : Tree}
    {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}
    {F : Cloth S A} [F.Still]
    {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] [LengthComplete C]
    {Λ : Type} [MeasurableSpace Λ]
    {Z : C} {s : Studio M Z} {l : Ledger Λ Z}
    {f : AF G C} {y : Lens f (A 0) (w.eval Z)}

/-- Centered cells in ledger. -/
def Peace (s : Studio M Z) (l : Ledger Λ Z) (w : Tree) : Prop :=
  ∀ p P, (s.d w .one p).deg ((l.meter w .one).cell P) = 0

lemma record_exists (a : S.Illustration (F.m 0) s y) (hl : l.Valid s)
    (p : Peace s l w) :
    ∃ m : Meter F.Pool (LeafBox Λ w), Recorded y (l.meter w) m id := by
  classical
  let j (K : F.Pool) := y.cut (K 0)
  let d := l.meter w .one
  have t := a.shell.toTightAF
  have hj : Function.Injective j := by
    intro K L e
    have e := y.cut_injective t.faithful e
    exact ((K.at_le L 0).mp e.le).antisymm ((L.at_le K 0).mp e.ge)
  have lift (P) : ∃ K, j K = d.cell P := by
    by_cases h : MeasurableSet P
    · obtain ⟨e, i, r⟩ := (silver a.shell hl).minted h
      let cut X := (e X).range
      have c : y.cut (cut (A 0)) = d.cell P := by
        have r : y.send y (e (A 0)) = d.proj P := r .one
        rw [Lens.cut_range y _ t.exact, r, Meter.proj_range]
      have sends {X Y} (g : Mor X Y) : g.Sends (cut X) (cut Y) := by
        rw [Mor.sends_iff_push, i.push]
        exact inf_le_right
      refine ⟨⟨fun W ↦ cut (A W), ⟨⟨fun _ ↦ sends _, fun _ _ ↦ sends _⟩, fun k ↦ ?_⟩⟩, c⟩
      have g := a.charge k .one (cut (A 0))
      rw [Ticket.degree, show y.col .one = y from rfl, c, p] at g
      exact g
    · exact ⟨⊥, by rw [d.cell_not_meas h]; exact y.cut_bot⟩
  choose K hK using lift
  let m : Meter F.Pool (LeafBox Λ w) := {
    cell := K
    measure := d.measure
    cell_empty := hj (by rw [hK, d.cell_empty]; exact y.cut_bot.symm)
    cell_univ := hj (by rw [hK, d.cell_univ]; exact y.cut_top.symm)
    cell_inter h k := hj (by
      rw [hK, d.cell_inter h k, ← hK, ← hK]; exact (y.cut_inf t.exact ..).symm)
    cell_union h k := hj (by
      rw [hK, d.cell_union h k, ← hK, ← hK]; exact (y.cut_sup t.exact ..).symm)
    cell_not_meas h := hj (by rw [hK, d.cell_not_meas h]; exact y.cut_bot.symm)
    measure_apply h := by rw [d.measure_apply h, ← hK, ← y.cut_bot, t.cut_rk, t.cut_rk]; rfl
  }
  exact ⟨m, measurable_id, fun {P} _ ↦ hK P⟩

/-- Acquire a valid reel refining the ledger. -/
lemma reel_exists [ReelAPI] [StandardBorelSpace Λ]
    (a : S.Illustration (F.m 0) s y) (hl : l.Valid s)
    (p : Peace s l w)
    (ready : S.Runway (F.m 0)) (weft : Weft F)
    {ink : Pigment G} (tints : S.Tints ink) (sketch : Sketches (gallery ink) A) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (r : Reel F Ω) (row : Ω → LeafBox Λ w),
        Recorded y (l.meter w) r.m row ∧ r.Valid := by
  obtain ⟨m, z⟩ := record_exists a hl p
  obtain ⟨Ω, u, v, r, row, h, rfl, k⟩ := ReelAPI.exists_reel F ready weft tints sketch m
  refine ⟨Ω, u, v, r, row, ⟨h, ?_⟩, k⟩
  intro P p
  simpa [Meter.cell_map _ p] using z.cell p

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
