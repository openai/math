module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera
public import OAI.NumberTheory.Langlands.BUP.Map
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flip.FlipBook
public import OAI.NumberTheory.Langlands.ULPlan.Map
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Reading back a gel -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open Gear

variable {I : Type} {U : UFrame I}
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] (K : BUP U C)
variable {D : I → DGCat.{0}} [∀ i, Stable (D i)] (L : BUP U D)
variable (f : ∀ i, Gear (C i) (D i)) (F : Gear K.cat L.cat)

abbrev ticketQ : Gear K.pre K.cat := ⟨K.q,_,rfl⟩
abbrev ticketI (i) := Gear.ofStrict (K.eval i)

/-- Witnessing `Via`, with specific comparisons on representatives. -/
structure Receipt where
  pre : Gear K.pre L.pre
  paid : K.q.h ⋙ F.h ≅ pre.h ⋙ L.q.h
  row (i) : pre.h ⋙ (L.eval i).h ≅ (K.eval i).h ⋙ (f i).h
  top : Gel ((ticketQ K).seq F) (pre.seq (ticketQ L)) paid
  entry (i) : Gel (pre.seq (ticketI L i)) ((ticketI K i).seq (f i)) (row i)

lemma receipt [Gels] (v : K.Via L id (fun i => (f i).code) F.code) :
    Nonempty (Receipt K L f F) := by
  obtain ⟨p,h,e⟩ := v
  obtain ⟨paid,x⟩ := Gels.code.mp
    (show ((ticketQ K).seq F).code = ((ofMap p).seq (ticketQ L)).code from by
      rw [seq_code,seq_code,ofMap_code]; exact e.symm)
  choose row y using fun i => Gels.code.mp
    (show ((ofMap p).seq (ticketI L i)).code = ((ticketI K i).seq (f i)).code from by
      rw [seq_code,seq_code,ofMap_code]; exact h i)
  exact ⟨_,paid,row,x,y⟩


namespace Receipt

variable {K L f F} (r : Receipt K L f F)

variable [Serre.Available.{0}]
variable {A : I → Ac.{0}} [∀ i, Abel (A i)] [∀ i, Measured (A i)]
variable {w : ∀ i, AF (D i).triCat.ac (A i)}
variable (g : L.Gather (U.ranked A) w)

local notation "R" => U.ranked A

omit [Serre.Available] in
lemma use_ok {x y} (h : (R).ok x) (a : ∀ i, IsoA (x i) (y i)) : (R).ok y := by
  obtain ⟨m,h⟩ := h
  exact ⟨m,h.mono fun i hi => ((len _).iso (a i)).symm.trans_le hi⟩

lemma turn (x y x' y' : (R).cat)
    (a : ∀ i, IsoA (x.rep i) (x'.rep i)) (b : ∀ i, IsoA (y.rep i) (y'.rep i)) (p q)
    (e : ∀ i, Flip (a i) (b i) (p i) (q i)) :
    Flip ((R).iso x x' a) ((R).iso y y' b) ((R).map x y p) ((R).map x' y' q) := by
  change _ ≫ₐ (R).map .. = (R).map .. ≫ₐ _
  rw [← ULPlan.map_seq,← ULPlan.map_seq]
  exact congrArg _ (funext e)


/-- `Gather.app` by reading `paid` then `g` then `row`. -/
def gather : K.Gather R (fun i => (f i).ac.seq (w i)) where
  get := F.ac.seq g.get
  ok X := use_ok (g.ok (r.pre.h.obj X)) (fun i => (w i).iso (acIso ((r.row i).app X)))
  app X :=
    (g.get.iso (acIso (r.paid.app X))).trans <|
    (g.app (r.pre.h.obj X)).trans <|
    (R).iso _ _ (fun i => (w i).iso (acIso ((r.row i).app X)))
  natural a := by
    refine Flip.next (Flip.map g.get ?_) (Flip.next (g.natural (r.pre.h.map a)) ?_)
    · exact r.paid.hom.naturality a
    · refine turn _ _ _ _ _ _ _ _ fun i => Flip.map (w i) ?_
      exact (r.row i).hom.naturality a

include r in
lemma receives {W} (h : Receives L w W) :
    Receives K (fun i => (f i).ac.seq (w i)) (F.ac.seq W) := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨r.gather g,rfl⟩

end Receipt


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
