module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Ward

/-!
# When the statute can be activated

A Warrant intertwines farm sampler availability with a station
surface's physical toll behavior. We now have the currency to
post vertical fees on that surface.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Sampling Wall AG

universe u v
open _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type u} {U : UFrame I}
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

variable {O : Layer Q} {M : Farm O}
  {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul


namespace Statute

variable (s : Statute M C) (r : Station I l y) (a : Badges) (v : Viewport U)
  (P : Surface (U.Sky (r.poses a)) A)
  (w : Watcher r.v Q) (hv : w.view.Views a.slots)
  (L : EPicR M.special.gd)

structure Warrant : Prop where
  proper : s.Proper
  eligible : ∃ f, s.pass L f ∧ VitalAt r a v P w hv f

structure LongWarrant : Prop where
  proper : s.Proper
  long : s.Long
  eligible : ∃ f, s.pass L f ∧ UnboundedAt r a v P w hv f

def raw {Z : Finset ℕ} {v : I → Venue l y} (w : Watcher v Q) (hv : w.view.Views Z)
    (d : VDivR M.param) (i : I) (x : (v i).Pose Z) : ℝ :=
  (s.post d).atD (w.label hv i x) (w.back hv C i x)

/-- Sticker offered on the entire sky; its semantic content is on
tiers. -/
def ward (r : Station I l y) (U : UFrame I) (a : Badges)
    (w : Watcher r.v Q) (hv : w.view.Views a.slots) (L : EPicR M.special.gd) :
    Ward M (U.Sky (r.poses a)) where
  C := s.crop
  depth := s.depth
  L := L
  σ := r.s0.sigma a
  fee d := voice fun x => s.raw w hv d x.1 x.2

end Statute

namespace Watcher

variable (r : Station I l y) (U : UFrame I) (a : Badges)
  (w : Watcher r.v Q) (hv : w.view.Views a.slots)

structure Sound (D : Set (U.Sky (r.poses a))) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ r.Inlet U a (w.side hv)
  below : ∃ d > 0, r.Below U a d ⊆ D

lemma home : w.Sound r U a hv (r.Home U a) :=
  ⟨r.isOpen_home .., r.home_subset_inlet ..,
   1, one_pos, r.below_subset_home U a one_pos⟩

lemma below {d : ℝ} (pos : 0 < d) : w.Sound r U a hv (r.Below U a d) :=
  ⟨r.isOpen_below .., (r.below_subset_home U a pos).trans (r.home_subset_inlet ..),
   _, pos, .rfl⟩

lemma inlet : w.Sound r U a hv (r.Inlet U a (w.side hv)) :=
  ⟨r.isOpen_inlet .., .rfl, _, one_pos, (w.below r U a hv one_pos).sub⟩

end Watcher


/-- A detector test for an ordinary height: job at a good stand,
constant wing direction, fully supported within the desired domain
where this height asks at least the test's fee. -/
structure Test (r : Station I l y) (a : Badges) where
  b : Stand r.v a.slots
  R : ℝ
  fee : ℝ

variable (r : Station I l y) (a : Badges) (v : Viewport U)
  (w : Watcher r.v Q) (hv : w.view.Views a.slots)

variable {r a} in
structure Test.Sound (D : Set (U.Sky (r.poses a))) (h : U.Sky (r.poses a) → ℝ)
    (t : Test r a) : Prop where
  pos : 0 < t.R
  good : t.b.Good U r.v0.tariff
  staffed : t.b.Staffed r a U
  wing : t.R • 1 ∈ Crystal.wing t.b.cone
  sub : t.b.sky r a v (t.R • 1) ⊆ D
  supports : ∀ x ∈ t.b.sky r a v (t.R • 1), t.fee ≤ h x

variable {r a} in
def Detects (P : Surface (U.Sky (r.poses a)) A)
    (D : Set (U.Sky (r.poses a))) (h : U.Sky (r.poses a) → ℝ)
    (ts : Set (Test r a)) :=
  ∀ x : A,
    (∀ t ∈ ts, P.Covers x (t.b.sky r a v (t.R • 1)) (fun _ => t.fee)) →
    P.Covers x D h


structure Settlement (s : Statute M C) (L) : Prop where
  upper {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A] {P} :
    s.Warrant r a v (A := A) P w hv L → ∀ D, w.Sound r U a hv D →
    (s.ward r U a w hv L).Upper P D ∧ (s.ward r U a w hv L).Local P D ∧
    (s.ward r U a w hv L).tab P D = (s.ward r U a w hv L).tab P (r.Home U a)
  lights (D) (sound : w.Sound r U a hv D) (d) :
    let h := (s.ward r U a w hv L).fee d
    ∃ ts, Set.Countable ts ∧ (∀ t ∈ ts, Test.Sound v D h t) ∧
    ∀ {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A] {P},
      s.Warrant r a v (A := A) P w hv L → Detects v P D h ts
  long {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A] {P} :
    s.LongWarrant r a v (A := A) P w hv L →
    P.Rich (r.Abroad U a) ∧
    ∀ J, J ∈ M.special.gd.weak → J - L ∈ M.special.gd.weak → ∀ H : ℝ,
      TailLE (P.env (r.Abroad U a) (fun _ => H)) ⊥ (r.s0.sigma a * s.crop.gross J)

  lights_long (H : ℝ) :
    ∃ ts, Set.Countable ts ∧ (∀ t ∈ ts, Test.Sound v (r.Abroad U a) (fun _ => H) t) ∧
    ∀ {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A] {P},
      s.LongWarrant r a v (A := A) P w hv L →
      Detects v P (r.Abroad U a) (fun _ => H) ts

class WarrantLaw : Prop where
  settle {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {B : Type} [Fintype B] [DecidableEq B]
    {I : Type u} {U : UFrame I}
    {Q : Shape (l.roster B)} {C : Scene Q l.field}
    {O : Layer Q} {M : Farm O}
    (r : Station I l y) (a : Badges) (v : Viewport U)
    (w : Watcher r.v Q) (hv : w.view.Views a.slots) (s : Statute M C) (L) :
    Settlement.{u,v} r a v w hv s L


namespace Statute

variable {r a v w hv} [WarrantLaw.{u,v}]
  {s : Statute M C} {P : Surface (U.Sky (r.poses a)) A}
  {L : EPicR M.special.gd}
  (h : s.Warrant r a v P w hv L)
  {D : Set (U.Sky (r.poses a))}
  (sound : w.Sound r U a hv D)
include h sound

lemma Warrant.upper : (s.ward r U a w hv L).Upper P D :=
  ((WarrantLaw.settle ..).upper h D sound).1

lemma Warrant.local : (s.ward r U a w hv L).Local P D :=
  ((WarrantLaw.settle ..).upper h D sound).2.1

lemma Warrant.tab_eq :
    (s.ward r U a w hv L).tab P D = (s.ward r U a w hv L).tab P (r.Home U a) :=
  ((WarrantLaw.settle ..).upper h D sound).2.2

omit h sound

lemma LongWarrant.rich (h : s.LongWarrant r a v P w hv L) :
    P.Rich (r.Abroad U a) :=
  ((WarrantLaw.settle ..).long h).1

lemma LongWarrant.tail (h : s.LongWarrant r a v P w hv L)
    {J} (weak : J ∈ M.special.gd.weak) (big : J - L ∈ M.special.gd.weak) (H : ℝ) :
    TailLE (P.env (r.Abroad U a) (fun _ => H)) ⊥ (r.s0.sigma a * s.crop.gross J) :=
  ((WarrantLaw.settle ..).long h).2 J weak big H

end Statute
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
