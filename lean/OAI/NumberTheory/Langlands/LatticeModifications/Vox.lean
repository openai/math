module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.LocalGeneric
public import OAI.NumberTheory.Langlands.LatticeModifications.Cloth
public import OAI.NumberTheory.Langlands.WaveChoir
public import OAI.NumberTheory.Langlands.Score.Score

/-!
# One physical evaluation

No laws asserted here. In applications, `wire` is a KitRep in formal bundles,
the weaver is tensor product on the generic fibers, and the score map is
recession of the local row realization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open EN
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit}

/-- Local physical evaluation: printed choir. -/
structure Vox (R : RateAtlas K) (p : Nat.Primes) (C : Ac.{0})
    [Abel C] [TauDepth C] [Measured C] [LengthComplete C] where
  wire : Lab K → FB C
  weave : Weaver (fun A => Sb (gen C (wire A)))
  geo : Geo K
  score {A : Lab K} : RayBeam (State geo A) → Score (Sb (gen C (wire A)))
  choir : Choir R geo p
  tuner : Tuner

variable {R : RateAtlas K} {p : Nat.Primes}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

namespace Micro
/-- Scanner enters at score s; workers at score 0. -/
def fee (m : Micro) (s : ℝ) : m.Leaf → ℝ
  | none => s
  | some _ => 0
end Micro

namespace Vox
variable (D : Vox R p C)

abbrev cuts (A : Lab K) := Sb (gen C (D.wire A))

variable {Leg : Type} {c : ClockData Leg} {h : Chassis c}
variable {m : Micro} {l : m.Leaf}

abbrev vibe (S : h.Songs p m l) := D.choir.vibe D.tuner S

variable [Fintype Leg] (x : Chip)

abbrev signal (S : h.Songs p m l) := D.score ((D.vibe S).voltage x)

open Classical in
/-- Voltage tail. The threshold is q above peak² (for workers, normally q=0). -/
def leaf (S : h.Songs p m l) (q : ℝ) : D.cuts (h.leafLab R x m l) :=
  if (D.vibe S).Taut x then (D.signal x S).ge (m.peak ^ 2 + q) else ⊥

lemma leaf_eq {S : h.Songs p m l} (hv : (D.vibe S).Taut x) (q : ℝ) :
    D.leaf x S q = (D.signal x S).ge (m.peak ^ 2 + q) :=
  ite_eq_left hv

lemma leaf_antitone (S : h.Songs p m l) : Antitone (D.leaf x S) := by
  intro a b hab
  unfold leaf
  split
  · exact (D.signal x S).ge_antitone (by gcongr)
  · exact le_rfl

/-- Rectangular chip cut (pruned). -/
def chip (t : TrimBits) (S : ∀ l, h.Songs p m l) (s : ℝ) :
    D.cuts (h.keptLab R x m t) :=
  D.weave.tuck (fun l => D.leaf x (S l) (m.fee s l)) (t.leaves m)

end Vox

end OAI.NumberTheory.Langlands.LatticeModifications
