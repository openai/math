module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SilhouetteStage

/-! # Activated foyer and plaque witnesses

Link to `Union.Foyer.Brace`. Fix the witnesses in `PaidAt` (see `Sheet`).
Given also `Armoire` and `Cove`, we can get `Brace`, with those same
witnesses, at any `Arena` on this palette. No charges are used here. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  (D : Daylight S) (r : Reservoir)
  (s : Siting W)

/-- Venue at a palette. -/
structure Arena {I : Type} (z : Union.Foyer s.P I) : Prop where
  wide : 1 ≤ z.H
  act : s.P.ActDeck z.G z.deck z.m z.width

variable {s} in
lemma Visit.arena (z : Visit s) : Arena s z.foyer := ⟨z.wide,z.act⟩

variable
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  (G₀ : Face) (K : Set S.clock.Color)
  {ι : Type} {Q : (s.g.shape s.g.base).Center} {t : ι → Locker.Request Q}

structure Sheet (p : ∀ i, (t i).Package) (Y : ι → Set (Root s.g))
    (v : ι → S.FanMap) (o : ι → KH.Ribbon s.P.out S) : Prop where
  stock i : Stock r s (t i) (p i) (Y i)
  clear i : ((t i).salon (p i) (Y i)).pantry.Clear D r K s.P.t G₀ s.j (v i) (o i)
  disjoint : Pairwise fun i j => Disjoint ((v i).coin s.P.l) ((v j).coin s.P.l)

variable {D r s G₀ K}
  {p : ∀ i, (t i).Package} {Y v o}

lemma Sheet.paid (h : Sheet D r s G₀ K p Y v o) : PaidAt D r s G₀ K t v o :=
  ⟨fun i => ⟨_,_,h.stock i,h.clear i⟩,h.disjoint⟩

lemma PaidAt.witnesses (h : PaidAt D r s G₀ K t v o) :
    ∃ (p : ∀ i, (t i).Package), ∃ Y, Sheet D r s G₀ K p Y v o := by
  choose p Y f using (fun i => h.paid i)
  exact ⟨p,Y,fun i => (f i).1,fun i => (f i).2,h.disjoint⟩

lemma Sheet.brace {I : Type} {z : Union.Foyer s.P I}
    (h : Sheet D r s z.G K p Y v o) (ward : Locker.Armoire s.g r)
    (cover : Cove s.g K s.P.t z.G s.j) (site : Arena s z) :
    ∃ bare, z.Brace D r K s.j bare (fun i => ((t i).salon (p i) (Y i)).pantry) v o := by
  obtain ⟨k,Z,valid,_⟩ := ward.plain Q
  exact ⟨Locker.box k Z,s.ready.viable,site.wide,site.act,⟨cover,valid⟩,h.clear,h.disjoint,
    fun i x _ => (t i).toll (p i) (Y i) k Z (v := v i) (w := v i) Set.Subset.rfl x⟩

lemma paid_ambient : Paid D r s t v o ↔ PaidAt D r s s.G s.K t v o :=
  ⟨fun h => ⟨h.paid,h.disjoint⟩,fun h => ⟨h.paid,h.disjoint⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
