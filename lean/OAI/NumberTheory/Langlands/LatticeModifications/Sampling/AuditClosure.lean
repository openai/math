module

public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Audit
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Audit
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.SeaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.NormalizationClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory
open scoped AG.Concrete LatticeModifications.Concrete

attribute [local instance] Shape.bedAPI_closed Shape.rateAPI_closed

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {D : Setting R} {r : Reading D O} {d : ℕ}

public theorem audit {σ : Type} [Finite σ] {Y : Deck O σ}
    (hy : Y.Valid) (hd : d = Nat.card S.Rung + Nat.card σ)
    {s : Y.special.gd.Pixel} (hp : PQPProper (s.inc ≫ Y.special.map))
    {H : Hasse s d} (k : Ledger H r) :
    Audit k := by
  let C : Salt.Coast D O σ d := ⟨r,Y,s,hy,hp,hd⟩
  exact (Salt.spring C).audit (Salt.armada_closed S) k

public theorem model_audit {T : Trait S} {M : Model O T}
    (hm : M.Valid) (hd : d = Nat.card S.Rung)
    {s : M.deck.special.gd.Pixel} {H : Hasse s d} (k : Ledger H r) :
    Audit k := by
  have p := Fid.Source.model_pass hm
  refine audit p.firm.toValid (by simp [hd]) ?_ k
  have := p.pixel s
  exact (PQPProper.of_closedImm this.1 p.firm.sp this.2.2.1).comp (hm.proper.base M.deck.cart)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
