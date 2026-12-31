module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Temperature
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit

/-!
# Furnace years

Annual hypotheses used to price bare cubes and supply steam.

Includes the shelf used in the same context.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Mirror.Gear

/-- The full shelf: all cuts are salable. -/
def fullShelf (G : Gear) : Shelf G.c where
  sal := fun _ => True
  top _ := trivial
  sup := by intros; trivial
  bot _ := trivial
  inf := by intros; trivial
  map := by intros; trivial
  comap := by intros; trivial
  wr := by intros; trivial

theorem On.stock {G : Gear} (h : G.On) (L : Shelf G.c) : Custodian.Stock (g := G) L where
  ranks := h.ranks
  ready := {
    rotors := h.rotors
    floats := h.floats
    covers := by
      intro X A _
      obtain ⟨F,P,hf,p,hp⟩ := h.covers A
      exact ⟨F,P,hf.rank,p,trivial,hp⟩
  }

end Mirror.Gear

namespace Boiler

open Mirror (Gear)
open Dust

/-- One year with the desired supply and pricing rules. -/
structure Fired (G : Gear) (B : Badges) (m : Mill G.N Badge) : Prop where
  gear : G.On
  valid : m.Valid B
  separates : m.b.Separates B
  light : m.Light G.c.rank B
  spigot j : j ⊆ B → Fire.Open G.c.rank ⟨_,m.turn {j} j false⟩

section

variable {G : Gear} {B : Badges} {K : Ac.{0}} [Tensor K]
  {F : TFun K G.N} {m : Mill K Badge}
  {p : Chart m F}

set_option backward.isDefEq.respectTransparency.types false in
theorem Fired.via_chart (on_ : G.On)
    (hv : p.mill.Valid B) (hot : m.Heated B) (quot : p.Quotient B)
    (sep : p.book.Separates B) (ht : p.mill.Light G.c.rank B) :
    Fired G B p.mill where
  gear := on_
  valid := hv
  separates := sep
  light := ht
  spigot j hj := by
    let e := F.bipIso (m.b.v j) (m.b.v j)
    have hs : {j} ⊆ B.powerset := Finset.singleton_subset_iff.mpr
      (Finset.mem_powerset.mpr hj)
    have rb := (hot _ hs j (Finset.mem_singleton_self j)).map F.toSTFun
    refine ⟨_, _, p.db j ≫ₐ bip.fst,
      ⟨(p.base j).up ≫ₐ bip.inl ≫ₐ e.inv, ?_⟩, ⟨rb, ht _ hs⟩, ?_⟩
    · simp only [Chart.db, e, Chart.mill, Chart.book, Mor.seq_assoc]
      rw [IsoA.inv_hom_seq, bip.map_fst, raₐ% bip.inl_fst]
      exact quot.split hj
    · simp only [Spigot.post, Spigot.map, Chart.mill, Mill.turn, Mill.proj, Mor.seq_assoc,
        wr_seq]
      rfl

theorem Fired.of_chart [ChartKit] (on_ : G.On)
    (hv : m.Valid B) (hot : m.Heated B) (quot : p.Quotient B)
    (sep : p.book.Separates B) (ht : p.mill.Light G.c.rank B) :
    Fired G B p.mill :=
  .via_chart on_ ((ChartKit.law p B).mill hv quot) hot quot sep ht

end

end Boiler
end OAI.NumberTheory.Langlands.LatticeModifications
