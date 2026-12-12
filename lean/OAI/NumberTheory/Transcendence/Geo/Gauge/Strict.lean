module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys
public import OAI.NumberTheory.Transcendence.Groups.RSys.Strict
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
import OAI.NumberTheory.Transcendence.Geo.Gauge.Solution

/-! # All slots are present for gauges -/

public section

namespace OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] (s : K →+* ℂ) [Cell.HBFinite]

lemma GSys.cells_strictSlots : (GSys.cells s).StrictSlots := by
  intro a h
  let p (v : GaugeVertex s) : (cells s).Obj :=
    ⟨v.X.gsys s v.i v.b, Cell.cells_gsys s v.b⟩
  obtain ⟨g, hg⟩ := (gaugeDiagram_holds_iff (fun v => a (p v))).mp {
    fixed h := False.elim h
    arr := fun {v w f} hf => h.arr (v := p v) (w := p w) (f := f) (fun i => i.holds.arr hf)
    pair := fun {v w u f} hf =>
      h.pair (v := p v) (w := p w) (u := p u) (f := f) (fun i => i.holds.pair hf) }
  refine ⟨g, ?_⟩
  rintro ⟨_, X, i, b, rfl⟩
  exact (congrFun hg ⟨X, i, b⟩).symm

lemma isNori_strictSlots : (IsNori s).StrictSlots :=
  (GSys.cells_strictSlots s).generate

end OAI.NumberTheory.Transcendence
