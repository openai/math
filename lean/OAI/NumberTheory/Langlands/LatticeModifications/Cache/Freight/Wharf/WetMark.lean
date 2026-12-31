module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.SquareMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Replica
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Span

/-! Stamp-kicks via asynchronous offering and stamp fit for copies. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}


namespace Wharf
open Rig
variable {x : Wharf K I Z} {n : x.Next} {d : Bool}

omit [Serre.Available] in
private theorem gale {D : Type} {M : Machine D} {st : PIT.Station D} {p : Lamps M}
    {a b : Stamp M} {r} {mill : Kite.Mill} (u : mill.Wide)
    (w : Aboard st p) (s : a.Scaled st 1) (t : b.Scaled st 1) (g : BankZone st.U r) :
    ∃ k : Kite M a b, k.OpenSky st p r :=
  ⟨_,(u w).support s t g,(u w).firm s t g⟩

theorem gust [GeneralizedBooleanAlgebra Z] {s t} {mill : Kite.Mill} (u : mill.Wide)
    (b : x.Sound) (r : x.Rig d) (h : x.b.Stamped s t) (o : x.b.Offers) :
    Nonempty (Rising r s t) :=
  let ⟨_,left⟩ := gale u b.left at_init.left h.left r.gapOk
  let ⟨_,right⟩ := gale u b.right at_init.right h.right r.roomOk
  ⟨_,.kite _ left,_,right,.inl o⟩

namespace Next

structure Spire (n : x.Next) : Prop where
  kit : ∀ᶠ i in x.U.f, x.m.kit i ≤ n.m.kit i
  stamped : n.y.b.Stamped ((initL x).transfer n.rev) ((initR x).transfer n.rev)


theorem Spire.nest (d : Bool) (k : Spire n)
    {s : x.Score l} (l : s.stamp = initL x) (r : s.stamp' = initR x)
    (m : n.Match s) {v : n.y.To H} (reg : n.y.b.Regular (m.score.flute v))
    {a p w} {e : n.valid p}
    (oa : x.Seed a) (ow : x.Grow w) (on : n.y.On a (n.copy e)) (g : n.y.Grow w) :
    n.y.b.Nest (m.score.flute v) m.score.stamp m.score.stamp' a w (n.copy e)
      (n.y.b.due (m.score.flute v) d a (n.copy e) w) := by
  have f := (on.order _ g).nest d reg
  rw [show m.score.stamp = (initL x).transfer n.rev from congrArg (·.transfer n.rev) l,
      show m.score.stamp' = (initR x).transfer n.rev from congrArg (·.transfer n.rev) r]
  exact ⟨f.static,g,f.moving,k.stamped,
    ⟨on.seed,f.here.white,x.b.left.fits_seed k.kit rfl oa,x.b.left.fits_packet k.kit rfl p⟩,
    f.there.mono fun i q => ⟨g,q.white,x.b.right.fits_seed k.kit rfl ow,
      x.b.right.fits_packet k.kit rfl (s.tick i)⟩⟩

