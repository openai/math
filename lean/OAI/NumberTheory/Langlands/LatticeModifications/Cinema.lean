module

public import OAI.NumberTheory.Langlands.LatticeModifications.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.BountyTrusted
public import OAI.NumberTheory.Langlands.FareUtil

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Scene.Passbook.Booth

open Langlands
open _root_.Filter _root_.Topology Lab Langlands.Euler
open scoped CoeffNorm

open Film Wall.Ordnance
open scoped NNRat

variable {σ : Type} [Finite σ] {L : Lab σ} {A : Scene L} {d : Direction L}
    [Module ℚ≥0 d.desk.E] {m : Seal.Mode} {D : ℕ} {P : A.Passbook d}

lemma value [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    (h : P.Booth m D) (eq : P.till.Equipped D)
    {s y t r z x l M a}
    (hy : L.NN y) (c : d.Cheap s t r (d.old.vec y))
    (p : Box L y r z x l M a) (Y) :
    ‖runeAt x l (P.film m D Y s)‖ ≤
      rateCap t l.length D r M a * ((A.sec m).P.fare z Y).m := by
  obtain ⟨X,k⟩ := h.pull Y
  have p' := p.map h.valid.direction.safe h.valid.direction.zero
  have e := c.eligible hy
  refine le_of_tendsto_of_tendsto
    (tendsto_linear_degree (A := runeAt x l) (L := fun _ => runeAt x l)
      (.of_forall fun _ => h.watch_le e _) (h.collapse k e) (fun _ => tendsto_const_nhds)).norm
    ((h.fare k p.ok).fare_m.const_mul _) (.of_forall fun i => ?_)
  dsimp only
  rw [runeAt_watch]
  have v := eq.value_le p'.ok p'.aspect p'.point ((c.smul p.unit).mono p'.lower) _ p'.asks (X i)
  rw [List.length_map] at v
  exact v

end Scene.Passbook.Booth

open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film Wall Wall.Ordnance

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
variable {P : LatticeModifications.Scene (orthant σ)} {n : Seal.Mode} {D : ℕ}
namespace Film.DepthModule
open scoped NNRat
scoped instance (q : Counter S σ) : Module ℚ≥0 q.dir.desk.E :=
  inferInstanceAs (Module ℚ≥0 q.E)
end Film.DepthModule

namespace Wall.Ordnance.ChartBook.Stand
open scoped Film.DepthModule

def matinee (a : b.Stand P) (n : Seal.Mode) (D : ℕ) (Y : (P.sec n).C.Obj) :
    Matinee b where
  dim := D
  wage l := b.scaleGloss l ((a.bounty n).stamp Y)
  mass z := ((P.sec n).P.fare z Y).m

structure Cinema (a : b.Stand P) (n : Seal.Mode) (D : ℕ) : Prop where
  booth {X} : b.shelf.Active X → (a.book X).Booth n D
  equipped {X} : b.shelf.Active X → (a.book X).till.Equipped D
  pays : (a.bounty n).Pays (tariff D)
  ready : P.Ready
  staffed : (P.sec n).Staffed

lemma Cinema.matinee_valid [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    {a : b.Stand P} (h : a.Cinema n D) (Y) :
    (a.matinee n D Y).Valid where
  trusted _ := (h.pays.trusted Y h.staffed).scaleGloss _
  reflects hx := fun e l => (h.booth hx).rune_film Y e l
  value hx := fun hy c p => (h.booth hx).value (h.equipped hx) hy c p Y

end Wall.Ordnance.ChartBook.Stand
end OAI.NumberTheory.Langlands.LatticeModifications
