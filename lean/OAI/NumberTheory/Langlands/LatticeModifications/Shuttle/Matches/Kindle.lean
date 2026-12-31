module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.LeaguePlay
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.ColdSteam
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pantry.Hearth

/-!
# Single tick ignition from a playing field
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open _root_.CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

variable {R : DGCat.{0}} [Stable R]
variable {p : Pantry R.triCat} {F : (R ⇉ yard U A).Obj}

variable [RoofLaw] [BUP.Law] [U.CI]

variable {ι : Type} {d : ι → ℕ} {m : ℤ} {r : Run ι m}
variable {g : (harbor U A).Ride (harbor U B) (Probe.SubLine.shape d r.patch)}
variable {N H : (Probe.cat ℚ d (harbor U A).sea).Obj}
variable {n : ℕ}

def Ice (B : I → Heart) (tips : Entries A → Prop) (V : (harbor U A).sea.Obj) :=
  ∃ X, (harbor U A).Tickets X V ∧ Chill B tips X

def Dry (e : Test A B) (tips : Entries A → Prop) (X : (yard U A).Obj) :=
  Chill B tips X ∧ Vol e X

/-- One tick's field data. -/
structure Venue (p : Pantry R.triCat) (F : (R ⇉ yard U A).Obj)
    (g : (harbor U A).Ride (harbor U B) (Probe.SubLine.shape d r.patch))
    (n : ℕ) (N : (Probe.cat ℚ d (harbor U A).sea).Obj) where
  test : Test A B
  tips : Entries A → Prop
  stock : Entries A → Prop
  move : Family A B
  law : Compact U test stock tips move
  fits : ∀ X, stock X → FitsShift (D := (yard U A).triCat) (p.stock n) F.h
    (-r.degree (n+1)) (skiff U X)
  old : ∀ j, j < n → ∀ X, p.stock j X → Dry test tips (F.ob X)
  aux : ∀ x, 0 ≤ x → Ice B tips (N.ob (Probe.corner d x))
  sync : Follows (dst move) (fun X => (g.ground.ob X).ob (r.spot d (n+1)))

omit [RoofLaw] [BUP.Law] [U.CI] in
lemma dry_stable (e : Test A B) (tips : Entries A → Prop) :
    (yard U A).triCat.Stable (Dry e tips) :=
  (chill_stable ..).and vol_stable

open Pantry

lemma Venue.spark [RangeLaw.{0}] (v : Venue p F g n N)
    {f : H ⟶ N} (st : Steams (harbor U B) f) :
    p.Spark F n (H.ob (Probe.corner d 0))
      (fee r (harbor U B).price (harbor U B).arch g.glass n) := by
  intro X x Y t W w
  have dy : Dry v.test v.tips Y :=
    ⟨chill_leg st v.aux t, v.law.vac.paid.vol t.bulk⟩
  have dx : Dry v.test v.tips (F.ob X) :=
    Batch.stable x ((dry_stable ..).comap F.exact) (by
      rintro Z ⟨j,h,z⟩
      exact v.old j h Z z)
  have dW := (dry_stable ..).right w dx dy
  have fits : ∀ M, v.stock M →
      FitsShift (D := (yard U A).triCat) (p.portion n) F.h (-r.degree (n+1)) (skiff U M) := by
    intro M h
    obtain ⟨G,a,b⟩ := v.fits M h
    exact ⟨G,.item a,b⟩
  obtain ⟨G,Z,a,b,c⟩ :=
    v.law.play (C := R.triCat) F.h stack_batch _ fits dW.1 dW.2 (r.err_pos n)
  refine ⟨G,Z,a,b,fun _ V k => ?_⟩
  have ticket : (harbor U B).Tickets ((g.ground.ob Z).ob (r.spot d (n+1))) V :=
    ⟨k.some.symm⟩
  refine le_of_tendsto (ticket.r _) ?_
  filter_upwards [c,v.sync Z] with i bound e
  exact ((price _).r_iso _ e.some).le.trans bound

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
