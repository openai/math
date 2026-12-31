module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Bond

/-! Annual panels sliced at an epoch, matching repeated sheets. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Rees Filter Supply

variable {I : Type} {B : Machine I} {p : Lamps B} {D : Type} {U : UFrame I}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}
variable {s : Scope μ Ω} (P : Register p s.R D)

namespace Scope

variable (s)

abbrev annum (b : Batch B.N) := Office.forms (s.R.machine B) (s.R.parcel B b)

def stampYear (b : Batch B.N) (t : s.R.T) : Receipts B b :=
  fun i j =>
    let r := s.annum b (t,i) j
    ⟨r.root, r.rest, r.fee⟩

lemma stampYear_valid (money : Wealth B) {b : Batch B.N} (ok : OnBook U b) (t) :
    Receipts.Valid U (s.stampYear b t) := by
  apply ok.mono
  intro i hi j
  let k := Office.file_valid (M := s.R.machine B) (i := (t,i)) (money i) (hi j)
  exact ⟨k.principal, k.rest, k.mint⟩

lemma annum_valid (money : Wealth B) {b : Batch B.N} (ok : OnBook U b) :
    Receipts.Valid (s.R.frame U) (s.annum b) := by
  refine Wealth.forms (fun y => money y.2) ?_
  change ∀ᶠ t in s.R.U.f, OnBook U b
  exact Eventually.of_forall fun _ => ok

end Scope

variable (s B D) in
structure Stamp where
  pack : Batch B.N
  tag : Entry (s.R.Year I) D

namespace Stamp
variable (x : Stamp B D s)

abbrev upper : Sheet (s.R.machine B).N D :=
  ⟨s.R.parcel B x.pack, x.tag⟩

abbrev rates (t : s.R.T) (m : s.R.M t) :=
  P.prices t m x.tag.yaw

abbrev cells (b : Bool) (t : s.R.T) (m : s.R.M t) (i : I) : Sb (glow p x.pack i) :=
  (s.spectrum P).cell x.upper b (t,i) m

abbrev panel [Serre.Available.{0}] (U : UFrame I) (b : Bool) :
    Chest.Panel s p U x.pack :=
  fun t m => (wheel U p).fuse.cut (x.cells P b t m)

lemma panel_eq [Serre.Available.{0}] (b : Bool) (t : s.R.T) (m : s.R.M t) :
    x.panel P U b t m = (x.rates P t m).cutAt U (s.stampYear x.pack t) b :=
  rfl

abbrev lift (y : Stamp B D s) (f : Tape B x.pack y.pack) :
    MX (s.R.machine B) x.upper.box y.upper.box :=
  fun i _ => f i.2

open scoped ENNReal Topology

abbrev acolyte (k : s.R.Pick) :=
  (s.spectrum P).pick (fun i => k i.1)

lemma sends (money : Wealth B) {u : Station I} (y : Stamp B D s)
    (ok : OnBook u.U x.pack) (ok' : OnBook u.U y.pack)
    (f : Tape B x.pack y.pack)
    (pass : (s.lease P u).pass false x.upper y.upper (x.lift y f))
    (k : s.R.Pick) (b : Bool) :
    Subtle (s.R.station u) (acolyte P k).lamp
      (fun i => (f.map p i.2).push (x.cells P b _ (k i.1) i.2))
      (fun i => y.cells P b _ (k i.1) i.2) := by
  have z := pass k b _ _ (s.annum_valid money ok) (s.annum_valid money ok')
  cases b <;> exact z

end Stamp

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
