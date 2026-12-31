module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Switchback
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Bazaar

/-! Guaranteed sale low data from rank-saturating core -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Projector

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {p q : Batch x.M.N} {p' q' : Batch y.M.N}



section
omit [Serre.Available.{0}]

def RichAux (x : Lot K I) :=
  ∀ᶠ i in x.U.f, ∀ a, ∃ w,
    (x.M.bench i).rank (x.wires i w) = (x.M.bench i).rank a

abbrev CoreGrain (K : Ac.{0}) (I : Type) := Grain (fun _ : I => K)

structure Copy (x : Lot K I) (a : CoreGrain K I) (v : Grain x.M.N) : Prop where
  word : a.w = v.w
  width : a.width = v.width
  rank : ∀ᶠ i in x.U.f,
    (x.M.bench i).rank ((x.grain a).aux i) = (x.M.bench i).rank (v.aux i)

theorem RichAux.copy (h : RichAux x) (v : Grain x.M.N) : ∃ a, Copy x a v := by
  obtain ⟨s,hs,c⟩ := eventually_iff_exists_mem.mp
    (h.mono fun i k => k (v.aux i))
  choose! w t using c
  change ∀ᶠ i in x.U.f, i ∈ s at hs
  exact ⟨⟨v.w, v.width, w⟩, rfl, rfl, hs.mono t⟩

theorem Copy.grown {a v} (h : Copy x a v) (g : x.hedge.Grown v) : x.hedge.Grown (x.grain a) where
  usage := h.word.symm ▸ g.usage
  width := h.width.symm ▸ h.word.symm ▸ g.width
  bound :=
    let ⟨c,k⟩ := g.bound
    ⟨c, (h.rank.and k).mono fun _ p => p.1.trans_le p.2⟩

end

structure BackSale (W : Strip u p p') (R : Region x.M) (R' : Region y.M) (v : CoreGrain K I) where
  core : CoreGrain K I
  copy : Copy x core (load p (x.grain v))
  f : Shoot x.M (x.grain core) (load p (x.grain v))
  k : Shoot y.M (y.grain (rep b.base core)) (y.grain (rep b.base core))
  g : Shoot y.M (y.grain (rep b.base core)) (load p' (y.grain (rep b.base v)))
  old : Switchback x.U f
  fu : f.tape.Uses x.U R
  ku : k.tape.Uses y.U R'
  gu : g.tape.Uses y.U R'
  sail : ∀ {s s' t t'} (S : Strip u s s') (T : Strip u t t') (d) (plug : P.Plugged),
    ((stackStrip S core T).place plug).Sail
      ((jointStrip d W (stackStrip S v T)).place plug)
      (x.v.map (leg d p s (x.grain v) t f).mx)
      (y.v.map (swing s' t' k).mx)
      (y.v.map (leg d p' s' (y.grain (rep b.base v)) t' g).mx)

theorem LowSale.back {W : Strip u p p'} {R R'}
    (h : LowSale W R R') (rich : RichAux x) (bank : BankZone x.U R)
    (v : CoreGrain K I) : Nonempty (BackSale W R R' v) := by
  obtain ⟨a,c⟩ := rich.copy (load p (x.grain v))
  obtain ⟨f,fu,o⟩ := paid_wire bank c.word c.rank
  obtain ⟨k,g,ku,gu,t⟩ := h a v f fu
  exact ⟨a,c,f,k,g,o,fu,ku,gu,t⟩

