module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Island
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Audit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Spring.Wind
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Proper.Port
import OAI.NumberTheory.Langlands.AG.Smooth

/-! Calibrating each ticket in a ledger. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open AG Space Wall _root_.CategoryTheory MeasureTheory GD.Pixel

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S}

private lemma stays {X : Special O} {p : X.gd.Pixel}
    (x y : RootPt X R.home) (j : R.JAll) (a h) (e : j • x = y.act a h) :
    point x.pt ⊥ ∈ p.set ↔ point y.pt ⊥ ∈ p.set := by
  change point (j • x).pt ⊥ ∈ p.set ↔ _
  rw [e]
  let b : X.gd.arr R.home :=
    ⟨y.pt, Shape.Actor.lower le_top a, by rw [X.input_zero]; exact h.lower _⟩
  exact (p.stable (point b ⊥)).symm

variable [NeZero O.level]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel}
  {r : Reading D O} {d : ℕ} {H : Hasse s d}

public lemma imprint [ChartDimAPI R.k] [S.BedAPI]
    (a : Armada S) (ho : O.Valid) (hy : Charted Y.special.space)
    (g : Cup.Stage O.spAct.gd s.gd (s.inc ≫ Y.special.map))
    (k : Ledger H r) (z) (hz : Y.Wet s z) (i) : Imprint k z i := by
  have di : DimLE (H.step d).space (S.overhead O.level) := by
    simpa using k.proper.dim (Fin.last d)
  have op := k.ribbon.open_base hy i
  have c := Cell.piece hy di k.ribbon i
  obtain ⟨x,U,u,v,ht,hu,e,eq⟩ := k.awarded i z hz
  have le := (k.ribbon.le i).trans (H.sub d)
  have stage := (stage_narrow hy (special_airy hy) le).comp g
  have m := a r c ho stage
  refine ⟨op, stage, c.dim, m.unit, ?_,
    ⟨x,u.app v,e,ht⟩, m.vol, stays, m.orbit⟩
  intro y
  obtain ⟨P,hP⟩ := m.unit.action
  obtain ⟨_,_,_,read⟩ := m.unit.chart P hP u hu v
  rw [m.fixed _ _ (u.app v), read, ECy.eval_pull op.etale hu]
  have low : ((k.ribbon.piece i).inc ≫ Y.special.base).app (u.app v) = x.badge.low O.level := by
    rw [x.low, ← e]
    rfl
  rw [low]
  exact eq

public lemma Spring.audit [ChartDimAPI R.k] [S.BedAPI] [S.RateAPI]
    (a : Armada S)
    {C : Coast D O σ d} (h : Spring C)
    {H : Hasse C.s d} (k : Ledger H C.r) : Audit k := by
  refine ⟨h.stage, h.dim, k.proper.line_port, h.wet, imprint a C.valid.layer h.firm.sp h.stage k, ?_⟩
  intro ν hν
  have root := Shape.RateAPI.root C.r C.valid.layer hν
  have all (z : ECy C.s.space (S.overhead O.level + d)) (hz : C.Y.Wet C.s z) :
      (C.r.rate ν).cup.app C.s.gd (C.s.inc ≫ C.Y.special.map) (List.replicate d H.line) z =
        k.integral (D.weight ν) :=
    k.budget ⟨_, _, z, rfl, root, hz, rfl⟩
  obtain ⟨z,hz⟩ := h.wet.exists
  exact ⟨hν.weight_nonneg, ⟨_, _, z, rfl, root, hz, (all z hz).symm⟩, all⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
