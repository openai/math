module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Hops
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.LiftOps
public import OAI.NumberTheory.Langlands.AF.AFAdd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-! # Slot arrow algebra -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

open Filter Topology
variable {I : Type} {U : UFrame I} {T : Arith} {a : Passage U (fun _ => R) T}
namespace Depot
open Filter Topology
variable {k : Kit l m} {d : Depot a k} {X Y Z V : d.Coach}
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

namespace Lift

section
variable [RelAPI]

def seq (h : Lift X Y) (g : Lift Y Z) : Lift X Z where
  core := h.core ≫ₐ g.core
  rel i := h.rel i ≫ᵣ g.rel i
  lifts := (h.lifts.seq g.lifts).congr (.of_forall fun i =>
    ((d.ground i).exactG.relMap_seq ..).symm)

def add (h g : Lift X Y) : Lift X Y where
  core := h.core + g.core
  rel i := h.rel i + g.rel i
  lifts := (h.lifts.add g.lifts).congr (.of_forall fun i =>
    ((d.ground i).exactG.relMap_add ..).symm)

omit [R.Ambient] in
lemma on_mor {L : Arith} {p : Passage U (fun _ => R) T}
    (j : I → AddMap L R) {A B : I → L.Bundle} {C D : T.Bundle}
    (b : Bridge p (Post.bundles j A) C) (e : Bridge p (Post.bundles j B) D)
    (f : ∀ i, Mor (A i).obj (B i).obj) :
    b.Lifts e (Post.rel j (fun i => ((A i).map _ (f i)).asRel))
      (b.mor e (fun i => (j i).c.map (f i))) := by
  refine (b.lifts_mor e _).congr (.of_forall fun i => ?_)
  rw [Post.rel,AF.relMap_asRel]
  exact congrArg Mor.asRel ((j i).bundle_map ..)

variable (X Y) in
def mor (p : ∀ i, Mor (X.body i).obj (Y.body i).obj) : Lift X Y where
  core := X.base.mor Y.base (fun i => (d.ground i).c.map (p i))
  rel i := ((X.body i).map _ (p i)).asRel
  lifts := on_mor d.ground X.base Y.base p

def identity (X : d.Coach) := mor X X (fun _ => aid _)

def negate (h : Lift X Y) := h.seq (mor Y Y fun _ => -aid _)

lemma identity_core (X : d.Coach) : (identity X).core = aid _ := by
  simp only [identity,mor,AF.map_aid]
  exact X.base.mor_aid

lemma negate_core (h : Lift X Y) : h.negate.core = -h.core := by
  simp only [negate,seq,mor,AF.map_neg,AF.map_aid]
  erw [Bridge.mor_neg,Bridge.mor_aid]
  simp


lemma slot_seq (h : Lift X Y) (g : Lift Y Z) (w) (hf : l.SlotOK 0 f) :
    (h.seq g).slot w f = h.slot w f ≫ₐ g.slot w f :=
  (h.seq g).slot_eq hf
    (((h.slot_lifts w hf).seq (g.slot_lifts w hf)).congr (.of_forall fun i =>
      ((d.mail w f i).exactG.relMap_seq ..).symm))

lemma slot_add (h g : Lift X Y) (w) (hf : l.SlotOK 0 f) :
    (h.add g).slot w f = h.slot w f + g.slot w f :=
  (h.add g).slot_eq hf
    (((h.slot_lifts w hf).add (g.slot_lifts w hf)).congr (.of_forall fun i =>
      ((d.mail w f i).exactG.relMap_add ..).symm))

lemma slot_mor (X Y : d.Coach) (p) (w) (hf : l.SlotOK 0 f) :
    (mor X Y p).slot w f =
      (X.pay w hf).mor (Y.pay w hf) (fun i => (d.mail w f i).c.map (p i)) :=
  (mor X Y p).slot_eq hf (on_mor ..)

lemma slot_identity (X : d.Coach) (w) (hf : l.SlotOK 0 f) :
    (identity X).slot w f = aid _ := by
  simp only [identity, slot_mor _ _ _ _ hf, AF.map_aid]
  exact (X.pay w hf).mor_aid

lemma slot_negate (h : Lift X Y) (w) (hf : l.SlotOK 0 f) :
    h.negate.slot w f = - h.slot w f := by
  simp only [negate, slot_seq _ _ _ hf, slot_mor _ _ _ _ hf, AF.map_neg, AF.map_aid]
  erw [Bridge.mor_neg,Bridge.mor_aid]
  simp
end
end Lift
end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
