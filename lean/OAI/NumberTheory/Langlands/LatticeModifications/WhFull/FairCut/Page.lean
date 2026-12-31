module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Claim
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Brill

/-!
# Challenger's reading page
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

open PIT FullTest Supply Filter Impeller

open scoped Ac

section PlainBundle

variable {I : Type} {M : Machine I} (p : Lamps M) (a : Batch M.N) (i : I)

def Plain (U : UFrame I) (a : Batch M.N) : Prop :=
  ∀ᶠ i in U.f, ∀ j, (a.words i j).Plain

/-- Packet standing as itself as an ordinary representative. -/
abbrev piece (j) :=
  (p i).eval (M.V i (a.words i j) ⊗ₒ a.termAux i j)

def coffer :=
  bipro (piece p a i)

/-- BP map into the year's glow. -/
def payin : Mor (coffer p a i) (glow p a i) :=
  bipro.desc fun j =>
    (p i).eval.map (M.orient i ((a i).term j)) ≫ₐ
      (p i).eval.map (M.into i (a i) j)

def plan (P : Plate p) : Sb (coffer p a i) :=
  (Cable.bp (piece p a i)).cut fun j =>
    (p i).wr (P.cut i (a.words i j)) (a.termAux i j)

variable {p}

/-- Candidate BP plate agrees on the packet's ordinary terms:
it suffices to check on each selector, asymptotically. -/
def Trial (s : Station I) (g : I → Marker) (a : Batch M.N) (P R : Plate p) : Prop :=
  ∀ A, Picks s.U a.words A →
    let L := fun i => P.cut i (A i)
    let H := fun i => R.cut i (A i)
    Ble s p g L H ∧ Ble s p g H L

variable (p) {a}

/-- Reading into q via the split. -/
def redeem {q} (f : Tape M a q) : Mor (coffer p a i) (glow p q i) :=
  payin p a i ≫ₐ f.map p i

end PlainBundle

open Emission Oriel EyeYear

section Year

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {m : T.Records}
    {q : Batch (x.machine m).N}
    (h : Ok U m q)
    (P : Plate (x.lamp m))
    {a : Batch (x.machine m).N} (f : Tape (x.machine m) a q)
    (k : (step x U).ok (coffer (x.lamp m) a))

abbrev redirect :=
  (step x U).map ((step x U).obj _ k) (vault U m h)
    (fun i => redeem (x.lamp m) i f)

abbrev deposit : Sb ((step x U).obj _ k) :=
  (step x U).sub _ (fun i => plan (x.lamp m) a i P)

/-- Split reading on the Year vault through challenger's plain BP plan. -/
structure Honors (wage : Sb (vault U m h)) : Prop where
  ok : (step x U).ok (coffer (x.lamp m) a)
  iso : (redirect h f ok).IsIso
  intact : (redirect h f ok).push (deposit P ok) = wage

end Year

class PageLaw : Prop where
  honors [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
      {d : ℚ} {w : Qty} {y : Col → ℝ} {g : I → Marker}
      {q : Batch (x.machine m).N} {r : Receipts (x.machine m) q}
      {P R : Plate (x.lamp m)} {a} {f : Tape (x.machine m) a q} :
    let t := {m.station U F with pad := d}
    Aboard t (x.lamp m) → (∀ i, (x.lamp m i).Balanced) →
    Spark t w y g q → Receipts.Valid U r →
    Fair t w y g P →
    Spark t w y g a → Plain U a → f.Neutral t (x.lamp m) →
    Trial t g a P R →
    ∀ h : Ok U m q, Honors h R f (price P r h)

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut
