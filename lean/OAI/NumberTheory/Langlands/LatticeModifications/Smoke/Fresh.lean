module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Garage

/-! Paying really every year in fresh banks -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open Pair Pair.Illum Filter Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J K : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} (e : Spool f U)

local notation "P" => U.ranked (fun _ => f.H)
local notation "Q" => U.ranked (fun _ => f.W.C)
local notation "F" => e.toEcho.F
local notation "A" => e.toEcho.A

local notation "S" => U.store (fun _ => f.T)

abbrev Pairing (x y : f.A U) := ∀ i, IsoA (f.W.F (x.rep i)) (f.W.F (y.rep i))

def paid {x y : f.A U} (u : Pairing x y) : IsoA (F x) (F y) := (Q).iso _ _ u

include e in
lemma annual {x y : f.A U} (h : ∀ i, len _ (x.rep i) = len _ (y.rep i))
    (r : I → f.T.Region) (k : ∀ i, f.T.Bank (r i)) :
    ∃ u : Pairing x y, ∀ i, f.W.stored.Supports (r i) (u i).hom := by
  let v i := (Pocket.shapely (d := f.W.stored) _
    (k i) e.toEcho.shapely _ _ (h i)).some
  exact ⟨fun i => (Pocket.forget ..).iso (v i),fun i => (v i).hom.2⟩

include e in
lemma lift {x y : f.A U} (u : Pairing x y)
    (r : I → f.T.Region) (h : ∀ i, f.W.stored.Supports (r i) (u i).hom) :
    e.toEcho.d.Supports (U.cls r) (paid e u).hom :=
  e.step.supports_map _ x y _ (Eventually.of_forall h)

include e in
lemma fresh {x y : f.A U} (h : ∀ i, len _ (x.rep i) = len _ (y.rep i)) :
    ∃ u : (S).Region → Pairing x y,
      ∀ᶠ r in (S).tails,
        e.toEcho.d.Supports (f.zone U \ r) (paid e (u r)).hom ∧
        e.toEcho.d.Supports (f.zone U \ r) (paid e (u r)).inv ∧
        ∃ v : I → f.T.Region, U.cls v = r ∧
          ∀ i, f.T.Tiny (v i) ∧ f.W.stored.Supports (f.regionSeed \ v i) (u r i).hom := by
  classical
  obtain ⟨_,bank⟩ := ((U.store_bank ..).mp e.shared.bank).exists
  let small (r : (S).Region) := if (S).Tiny r then r else ⊥
  have tiny (r) : (S).Tiny (small r) := by
    unfold small; split
    · assumption
    · exact (S).tiny_bot
  choose v cv tv using fun r => U.store_tiny_lift _ (tiny r)
  choose u w using fun r => annual e h (fun i => f.regionSeed \ v r i)
    (fun i => bank.sdiff (tv r i))
  refine ⟨u,(S).eventually_tiny.mono fun r tr => ?_⟩
  have c : U.cls (v r) = r := (cv r).trans (ite_eq_left tr)
  have s : e.toEcho.d.Supports (f.zone U \ r) (paid e (u r)).hom := by
    have s' : e.toEcho.d.Supports (f.zone U \ U.cls (v r)) (paid e (u r)).hom :=
      lift e (u r) _ (w r)
    rwa [c] at s'
  exact ⟨s,s.inv,v r,c,fun i => ⟨tv r i,w r i⟩⟩


/- For equal length only in the step, a fresh iso can still be
read annually: see `liftFresh`. -/
include e in
lemma freshMap {x y : f.A U} (h : len _ x = len _ y) :
    ∃ u : (S).Region → IsoA (F x) (F y),
      ∀ᶠ r in (S).tails,
        e.toEcho.d.Supports (f.zone U \ r) (u r).hom ∧
        e.toEcho.d.Supports (f.zone U \ r) (u r).inv := by
  classical
  let small (r : (S).Region) := if (S).Tiny r then r else ⊥
  have tiny (r) : (S).Tiny (small r) := by
    unfold small; split
    · assumption
    · exact (S).tiny_bot
  let v (r) := (Pocket.shapely (d := e.toEcho.d) _
    (e.shared.bank.sdiff (tiny r)) e.toEcho.stepShape _ _ h).some
  let u r := (Pocket.forget ..).iso (v r)
  refine ⟨u,
    (S).eventually_tiny.mono fun r tr => ?_⟩
  have a : e.toEcho.d.Supports (f.zone U \ small r) (u r).hom := (v r).hom.2
  have s : small r = r := ite_eq_left tr
  rw [s] at a
  exact ⟨a,a.inv⟩




/-- Literal reading of any step fresh arrow. -/
lemma liftFresh {x y : f.A U} {r} (hr : (S).Tiny r) {a : Mor (F x) (F y)}
    (ha : e.toEcho.d.Supports (f.zone U \ r) a)
    (v : I → f.T.Region) (hv : U.cls v = r) :
    ∃ g : AYear x y, e.toEcho.cue _ _ g = a ∧
      ∀ i, f.W.stored.Supports (f.regionSeed \ v i) (g i) := by
  subst r
  obtain ⟨g,s,t⟩ := e.step.lift (fun i => f.regionSeed \ v i)
    (e.shared.bank.sdiff hr) _ _ a ha
  exact ⟨g,t,s⟩



omit [Serre.Available] in
/-- A bench arrow has exactly the same support in stock or in bench. -/
lemma supports_iff (f : Starlight) {x y} (a : f.B.Arr x y) (r) :
    f.B.s.Supports r a ↔ f.W.stored.Supports r (X := f.t.contract x) (Y := f.t.contract y) a := by
  exact f.W.supports_pull_transport f.t.contract a r

lemma load_arg {x y : f.cord U}
    (a : AYear (f.via U x) (f.via U y)) :
    ((f.binding I).tassel e.step e.z).renderArr (x := x) (y := y) a =
      e.toEcho.cue _ _ a := by
  exact (Q).map_congr _ _ fun i => f.tight.arr_bind _



omit [Serre.Available] in
lemma together [U.CI] [Countable J] (want : (U.store (fun _ => f.T)).Region → J → Prop)
    (h : ∀ j, ∀ᶠ r in (U.store (fun _ => f.T)).tails, want r j) :
    ∃ r, ∀ j, want r j :=
  let k (T : Store.{0}) [DirectedStore T] (p : T.Region → J → Prop)
      (hp : ∀ j, ∀ᶠ r in T.tails, p r j) : ∃ r, ∀ j, p r j :=
    (eventually_countable_forall.mpr hp).exists
  k (S) want h

omit [Serre.Available] in
lemma covers (v : I → f.T.Region) (h : ∀ᶠ i in U.f, f.T.Tiny (v i)) :
    ∀ᶠ r in (S).tails, ∀ w : I → f.T.Region, U.cls w = r → ∀ᶠ i in U.f, v i ≤ w i :=
  (((U.store_tiny ..).mpr h).eventually_le).mono fun _ hr _ e =>
    (U.cls_le ..).mp (by rwa [e])


end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
