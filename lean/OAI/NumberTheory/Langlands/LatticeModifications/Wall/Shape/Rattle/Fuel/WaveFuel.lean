module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wave
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fuel
public import OAI.NumberTheory.Langlands.AG.BlowupAPI

/-! # Application to any lit roll with fuel -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [Crossing R.p R.k R.n R.E] [WaveAPI R]
  {S : Shape R} {r : S.Rattle} {A : Ordnance S}
  {o : r.Spark A} {f : Fuel o} {B : Ordnance r.dst}
  {l l' : ℕ} [NeZero l] {p : r.Roll A f.M B l l'} {m : ℕ}

theorem Fuel.wave (a : p.Lit fun z => (f.coal z).u)
    (k : S.Fits m l) (k' : r.dst.Fits m l') :
    p.Wave (fun z => (f.coal z).u) k k' :=
  a.wave (fun z => (f.coal z).ink_u ▸ (f.coal z).vertical _) k k'

theorem Fuel.Sound.tight [BlowupAPI] (h : f.Sound)
    (a : p.Lit fun z => (f.coal z).u)
    {k : S.Fits m l} {k' : r.dst.Fits m l'}
    (w : p.Wake (fun z => (f.coal z).u) k k')
    (z : r.Hot) (solo : r.Solo z.i z.a) : IntegralMap w.map :=
  (Fuel.wave a k k').tight w z ((h.solo z solo).1.ample _ (h.ideal z))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
