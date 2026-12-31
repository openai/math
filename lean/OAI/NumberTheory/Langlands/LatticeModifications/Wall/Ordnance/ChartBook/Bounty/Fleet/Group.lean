module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Carry
public import OAI.NumberTheory.Langlands.BUP.Summable.TakeCalc

/-! # Grouped wages -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

open Filter Topology
open Venue (Crew mix pool Purse)

variable {I : Type} {U : UFrame I} {V : I → Venue (orthant σ)}
  {b : A.ChartBook σ} {p : ∀ i, b.Bounty (V i)} {T : Tariff}

namespace Fleet

open Catalog (family)
variable [Price.InitialAPI] [BookLaw] (h : Fleet U p T) {x : A.Rig}
include h

omit [Price.InitialAPI] in
theorem wage_tendsto (a : b.shelf.Active x) {s} (hs : (b.q x).dir.Eligible s)
    {X : (mix U V).C.Obj} {l : (family U V).bup.pre.Obj}
    (e : (family U V).bup.ob l ≅ X) :
    Tendsto (fun i => (p i).wage x s (l.1 i)) U.f (𝓝 ((group U p).wage x s X)) :=
  have v := h.crew.stock.inPrint
  ((h.purse a hs).cash.summable v).tendsto_at v.valid e

theorem group_stable : (group U p).Stable T where
  funds a _ hy _ _ _ c :=
    (h.purse_y a hy c).funds h.crew (by simpa [mem_ctube]) (h.funds a hy c)
  isCharge a _ hs :=
    (h.purse a hs).cash.take_isCharge h.crew.stock.inPrint
  blend a _ _ _ z hs ht hw g := by
    funext X
    obtain ⟨_,⟨e⟩⟩ := h.crew.stock.inPrint.valid.exists_rep X
    exact tendsto_nhds_unique (h.wage_tendsto a hs e)
      (((h.wage_tendsto a ht e).add ((h.wage_tendsto a hw e).const_smul z)).congr'
        (h.pays.mono fun i hi => congrFun (hi.blend a hs ht hw g).symm _))

theorem group_pays : (group U p).Pays T := by
  apply h.group_stable.pays
  intro _ _ _ a d i j _ hs
  funext X
  obtain ⟨_,⟨e⟩⟩ := h.crew.stock.inPrint.valid.exists_rep X
  exact tendsto_nhds_unique (h.wage_tendsto d (j.eligible hs) e)
    ((h.wage_tendsto a (i.eligible hs) e).congr'
      (h.pays.mono fun _ hi => congrFun (hi.duet i j hs).symm _))

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
