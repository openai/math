module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WetBuild
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RecoverWet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WetStack
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Soundings

/-! # Realization of layers -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

lemma mini {R : Roster} {S : Shape R} {r : Reed S}
    (v : r.Valid) : MiniEtale r.base :=
  fun _ _ h => ⟨h.domain,v.etale h⟩

variable (R : Roster) [ChartedAPI R.k] [CourtyardAPI R.k] [MiniEtaleAPI R.k]

public theorem wet [ChartedExtra R.k] [EtaleSourceAPI R.k] [LiningAPI R]
    (diag : ∀ ⦃X Y : Space R.k⦄ ⦃f : X ⟶ Y⦄, MiniEtale f → Charted X →
      OpenImm (Space.diagonal f)) : WetAPI R where
  sp {S O} h := by
    obtain ⟨ch,m⟩ := h.tiny_sp R.line_pqp (S.atlas_pqp _)
    exact ⟨ch,fun _ _ hu => (m hu).etale⟩
  layer {S r} h :=
    h.inflates R.line_pqp (S.atlas_pqp _) (diag (mini h) h.chart)
  recover h := Layer.recover_iso _ h

lemma split (S : Shape R) : Splitting S where
  raw l := ⟨(S.atlas_pqp l).charted,fun _ _ hu => hu.etale⟩
  together {r s} h hr hs := by
    have c := (S.atlas_pqp s.level).charted
    have q := r.jointSquare s h
    have m := ((mini hs).base hs.chart c hr.chart q.flip).comp (mini hr)
    exact ⟨hr.chart.pullback hs.chart c q, fun _ _ hu => (m hu).etale⟩

public theorem bathe [Rainy R] [ScanAPI R] [ExhibitAPI R] : ScreenAPI R :=
  screen_of_split (split R)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
