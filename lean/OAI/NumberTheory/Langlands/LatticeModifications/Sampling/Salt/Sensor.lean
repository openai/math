module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Spring.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Audit
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Whir
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Assemble
import OAI.NumberTheory.Langlands.AG.Smooth

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open AG Space Wall Brackish _root_.CategoryTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}

open MeasureTheory GD
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  {Y : Deck O σ} {s : Y.special.gd.Pixel} {H : Hasse s d} {r : Reading D O}
  {k : Ledger H r} {ω : Brine D} {ν : D.Trace}

private lemma plist (a : Audit k) (i) :
    ∃ x : RootPt Y.special R.home,
    point x.pt ⊥ ∈ (k.ribbon.piece i).set ∧
    D.plaques.extend (k.ticket i).S = x.event r ∧
    0 < R.Haar (k.ticket i).K ∧ R.Haar (k.ticket i).K < ⊤ := by
  obtain ⟨z,hz⟩ := a.unique.exists
  have m := a.imprint z hz i
  obtain ⟨x,v,e,hx⟩ := m.issue
  refine ⟨x, ?_,hx.2, ?_⟩
  · rw [← e]
    exact (k.ribbon.piece i).mem (point v ⊥)
  · rw [hx.1]
    exact ENNReal.toReal_pos_iff.mp (m.vol x).2

lemma real_cost (a : Audit k) (b : Extends ω ν) (m : MildOn r ω s) :
    k.total ω ≠ ⊤ ∧ (k.total ω).toReal = k.integral (D.weight ν) := by
  have wt (i) : ticketWeight ω (k.ticket i) ≠ ⊤ ∧
      (ticketWeight ω (k.ticket i)).toReal = D.weight ν (k.ticket i) := by
    obtain ⟨x,hx,e,pos,-⟩ := plist a i
    have sm := m x (Pixel.le_iff.mp ((k.ribbon.le i).trans (H.sub d)) hx)
    rw [ticketWeight,Setting.weight,e,b _ (x.event_clopen r) sm,ENNReal.toReal_div]
    exact ⟨ENNReal.div_ne_top sm pos.ne',rfl⟩
  have fin i (_ : i ∈ Finset.univ) :
      ticketWeight ω (k.ticket i) * ENNReal.ofReal (k.mult i) ≠ ⊤ :=
    ENNReal.mul_ne_top (wt i).1 ENNReal.ofReal_ne_top
  refine ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.sum_ne_top.mpr fin), ?_⟩
  rw [Ledger.total,Ledger.integral,ENNReal.toReal_mul,ENNReal.toReal_sum fin,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal k.proper.pos.le]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul,(wt i).2,ENNReal.toReal_ofReal]
  exact_mod_cast k.nonneg i

lemma detect (a : Audit k) (pat : Patency r H) (pos : ∀ i, 0 < k.mult i)
    (fin : k.total ω ≠ ⊤) : MildOn r ω s := by
  apply pat
  intro y hy e
  obtain ⟨i,hi,-⟩ := k.ribbon.cover _ hy
  obtain ⟨x,hx,eq,-,small⟩ := plist a i
  obtain ⟨z,hz⟩ := a.unique.exists
  obtain ⟨-,j,_,_,-,ev⟩ := (a.imprint z hz i).orbit x y hx hi
  rw [ev,ω.invariant j (x.event_clopen r)] at e
  apply fin
  have hp : ENNReal.ofReal H.q ≠ 0 := (ENNReal.ofReal_pos.mpr k.proper.pos).ne'
  refine ENNReal.mul_eq_top.mpr (.inl ⟨pow_ne_zero d hp, ?_⟩)
  by_contra ne
  apply ENNReal.sum_ne_top.mp ne i (Finset.mem_univ i)
  rw [ticketWeight,eq]
  refine ENNReal.mul_eq_top.mpr (.inr ⟨ENNReal.div_eq_top.mpr (.inr ⟨e,small.ne⟩),
    (ENNReal.ofReal_pos.mpr ?_).ne'⟩)
  exact_mod_cast pos i

lemma radiant [ChartDimAPI R.k] [S.BedAPI] [S.WhirAPI]
    (hy : Charted Y.special.space) (a : Audit k) (l : Bill.Lights k.proper)
    (i : k.ribbon.I) : 0 < k.mult i := by
  obtain ⟨z,hz⟩ := a.unique.exists
  obtain ⟨x,U,f,v,-,hf,e,p⟩ := k.awarded i z hz
  let g := f ≫ k.ribbon.base i
  have hg : PQPChart g := ⟨hf.domain, ChartedAPI.etale_comp hf.etale
    (a.imprint z hz i).open_piece.etale⟩
  obtain ⟨b,-,pos,hb⟩ := l x (g.app v) e
  have hit : ((H.step d).inc ≫ Y.special.base).app (g.app v) =
      x.badge.low O.level := (congrArg Y.special.base.app e).trans x.low.symm
  rw [hb z hz, (S.whirLaw _).chart (Bill.terminal_whir hy k.proper) hg, hit] at pos
  rw [← p]
  exact Rat.cast_pos (K := ℝ) |>.mp pos

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
