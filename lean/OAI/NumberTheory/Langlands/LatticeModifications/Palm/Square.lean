module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Sustain.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Promenade
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.SaleLeg
import OAI.NumberTheory.Langlands.LatticeModifications.At
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Palm square: pull the blade salary

The average salary pulls back along the XP sustainable map. The bare seeds
are therefore evaluated at a retract, while the width contract concerns the
full fan column. After changing prices to width this retract must exhaust
the column, by equality of mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open CategoryTheory DG Lab Filter Topology
open Catalog (family)

variable {I ι κ : Type} {U : UFrame I}
  {L : Lab ι} {M : Lab κ} {p : Route ι κ} {B : Catalog U M} {d : ℕ}

open Keel Graph.Rep

/-- A particular witness to `Sustain`. -/
structure Run (X : Scene M) (n : Seal.Mode) (B : Catalog U M)
    (x : ∀ i, (yard.box X.seed).Rep (B.C i).Obj) where
  issue : B.bup.Issues x (B.bup.issue x)
  quiet : (B.bup.issue x).Quiet
  f : (X.sec n).C ⟶ B.book.C
  kept : X.seed.Rep B.book.C.Obj
  keep : (Fan.fromBox quiet).sustains kept
  sees : X.At n B.book.P.price kept 1 f

variable {A : Scene L} {X : Scene M} {m n : Seal.Mode}
  {x : ∀ i, (yard.box X.seed).Rep (B.C i).Obj}

theorem Sustain.run (t : Sustain X n B x) : Nonempty (Run X n B x) :=
  let ⟨a,b,_,_,⟨c⟩,d⟩ := t
  ⟨a,b,_,_,c,d⟩


private theorem iso_retract {C : TriCat.{0}} (P : Price C)
    {X Y : C} (r : Retract X Y) (l : P.mass X = P.mass Y) : IsIso r.i := by
  obtain ⟨Z,_,t⟩ := C.cone r.i
  obtain ⟨e,_⟩ := t.iso_biprod r.retract
  rw [P.mass_iso e, P.mass_biprod] at l
  exact t.iso₁ (P.mass_eq_zero_iff.mp ((add_eq_left).mp l.symm))

private theorem exhaust {V : Venue L} {S T : A.seed.Rep V.C.Obj}
    {f g} (a : A.At m V.P.price S 1 f) (b : A.At m V.P.price T 1 g)
    (r : Retract S T) : Nonempty (S ≅ T) := by
  have inst (i) : IsIso (r.i.app i) := by
    apply iso_retract (V.P.price L.base) (r.map (atObj i))
    change (V.P.price L.base).mass (S.obj i) = (V.P.price L.base).mass (T.obj i)
    rw [← (V.P.price L.base).mass_iso (isoAt a.gen.some i),
      ← (V.P.price L.base).mass_iso (isoAt b.gen.some i)]
    exact ((a.shows L.base_mem).mass _).trans ((b.shows L.base_mem).mass _).symm
  exact ⟨isoMk (fun i => asIso (r.i.app i)) r.i.naturality⟩

variable {k : ℝ} {y : ∀ i, (B.C i).Obj → ℂ} {wage : (A.sec m).C.Obj → ℂ}
  [BookLaw] [SealLaw] [Price.InitialAPI] (h : Loop L p B d)
  (a : A.Ready) (u : (A.sec m).Staffed) (v : (X.sec n).License L p)
  (s : Salary L p B k y)
include h a u s

private theorem take_retract
    {g} (c : Contract m p B g y wage)
    {S T} (q : B.bup.Issues g T) (r : Retract S T)
    (sold : A.SoldAt m B.book p S 1) :
    A.Tender m B.book p S (B.bup.take y) wage := by
  have w := h.dstaffed
  have z := h.dstock.inPrint
  have seats : ∀ ⦃z⦄, z ∈ L.tube → m.Complete ((dc L p B).book.P.price z) :=
    fun _ e => m.complete (z.complete e)
  obtain ⟨_, small⟩ := (a.soldAt_exchange h.licenseB w seats h.leg).mp sold
  rw [mul_one] at small
  obtain ⟨_, big, pay⟩ := c.promenade h u a s q
  obtain ⟨i⟩ := exhaust small big (r.map (postF _))
  rw [← s.collect h, a.tender_exchange h.licenseB w seats h.leg
    ((s.purse h).cash.take_through z)]
  exact (Scene.Payout.of_iso ⟨_, _, big, pay⟩ i.symm)


variable (R : Run X n B x)
include v

theorem Run.square {w : A.seed.Map X.seed}
    (sold : A.SoldAt m (X.sec n) p ((X.gen n).pre w) 1)
    (c : Contract m p B (fun i => ((x i).col 2).pre w) y wage) :
    A.Tender m (X.sec n) p ((X.gen n).pre w) (R.f.collect 1 (B.bup.take y)) wage := by
  have l := (Venue.Leg.of_shows v.toStaffed h.licenseB.toStaffed R.sees.shows).restrict h.safe
  have b := (a.soldAt_leg v h.licenseB l).mp sold
  rw [mul_one] at b
  have i : ((X.gen n).pre w).post R.f.h ≅ R.kept.pre w := isoPre R.sees.gen.some w
  apply (a.tender_leg v h.licenseB l (s.take_through h)).mpr
  let r : Retract R.kept ((B.bup.issue x).col 2) := ⟨_, _, R.keep.retract⟩
  exact (take_retract h a u s c ((R.issue.pre (yard.col _ 2)).pre w)
    (r.map (preF w)) (b.of_iso i)).of_iso i.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
