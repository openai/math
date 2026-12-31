module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SurfaceRain
public import OAI.NumberTheory.Langlands.AG.MiniEtaleBase

/-! # Restriction of an observation layer to special fibre -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Valid

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S}

lemma tiny (h : O.Valid) : MiniEtale O.forget :=
  fun _ _ hu => ⟨hu.domain,h.etale hu⟩

lemma tiny_sp [ChartedAPI R.k] [MiniEtaleAPI R.k]
    (h : O.Valid) (a : PerfectQP R.line) (b : PerfectQP (S.atlas O.level)) :
    Charted O.sp ∧ MiniEtale O.spBase := by
  have both := (a.prod b).charted
  exact ⟨h.charted.pullback b.charted both O.sp_floor,
    h.tiny.base h.charted both b.charted O.sp_floor⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Valid
