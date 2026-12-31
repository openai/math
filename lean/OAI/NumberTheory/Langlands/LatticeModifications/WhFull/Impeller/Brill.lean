module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Cinder
public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.File

/-!
# BP price file, broad version

Analog of `EyeYear.File`: over a spark batch (rather than same
annual width within-year) and allow padding. The marker
sequence is common across all terms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller

open PIT FullTest Supply Filter

open scoped Ac

section Annual

open EyeYear

variable {I : Type} {M : Machine I} {a : Batch M.N}

/-- Uniform marker array. -/
abbrev flag (a : Batch M.N) (m : I → Marker) : Stamping a := fun i _ => m i

variable (s : Station I) (p : Lamps M)
    (x : Qty) (y : Col → ℝ) (m : I → Marker) (r : Receipts M a)

/-- BP credential, same price semantics as in `EyeYear.Acquit`. -/
structure Cleared : Prop where
  spark : Spark s x y m a
  valid : Receipts.Valid s.U r
  aligned : ∀ᶠ i in s.U.f, a.Aligned i
  branch {z} : Picks s.U (entries (flag a m) r) z → ValidBranch s p x z
  ordinary {z} : Picks s.U (entries (flag a m) r) z →
    Fleck s x y m (fun i => (z i).r.root)
  loss : Thin s p (fun i => (bridge p r i).ker.obj)
  missing : Thin s p (fun i => (bridge p r i).range.quot)
  claim : ∀ᶠ i in s.U.f, ∀ P, (bridge p r i).push (paper p r i P) = P.claim r i

end Annual

open Emission Oriel EyeYear

section Price

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} (U : UFrame I) (F : Face) {m : T.Records}
    (d : ℚ) (w : Qty) (y : Col → ℝ) (g : I → Marker)
    {q : Batch (x.machine m).N} (r : Receipts (x.machine m) q)

/-- Receipt integrity, through chamber price. -/
structure Docket : Prop
    extends Cleared ({m.station U F with pad := d}) (x.lamp m) w y g r where
  ok : Ok U m q
  packed : (step x U).ok (purse (x.lamp m) r)
  iso : (ferry r ok packed).IsIso
  intact (P) : (ferry r ok packed).push (book r packed P) = price P r ok
  paper_le {P Q} :
    Tally (m.station U F) (flag q g) r P Q → book r packed P ≤ book r packed Q
  le {P Q} :
    Tally (m.station U F) (flag q g) r P Q → price P r ok ≤ price Q r ok
  eq {P Q} :
    Staple (m.station U F) (flag q g) r P Q → price P r ok = price Q r ok

end Price

class BrillLaw : Prop where
  valid {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
      {x y m} {a : Batch M.N} :
    Aboard s p → Spark s x y m a → ∃ r : Receipts M a, Receipts.Valid s.U r
  docket [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
      {d : ℚ} {w : Qty} {y : Col → ℝ} {g : I → Marker}
      {q : Batch (x.machine m).N} {r : Receipts (x.machine m) q} :
    let t := {m.station U F with pad := d}
    Aboard t (x.lamp m) → (∀ i, (x.lamp m i).Balanced) →
    Spark t w y g q → Receipts.Valid U r →
    Ok U m q → Docket U F d w y g r
  same [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
      {d : ℚ} {w : Qty} {y : Col → ℝ} {g : I → Marker}
      {q : Batch (x.machine m).N} {r : Receipts (x.machine m) q}
      {P Q} :
    let t := {m.station U F with pad := d}
    Aboard t (x.lamp m) → (∀ i, (x.lamp m i).Balanced) →
    Spark t w y g q → Receipts.Valid U r →
    Gleam t w y g P Q → ∀ h : Ok U m q, price P r h = price Q r h

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller
