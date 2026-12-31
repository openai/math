module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Ring

/-! # Partial stamp switch -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Probe Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {α : house x U F m ⟶ house y V F n} {H : Heart}

/-- A permanent-stamp pole matched (at some net vertices) to an
override stamp. Permanent via may differ by a coefficient change.
No positivity hypothesis for override. -/
structure Knock (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
    {d : σ → ℕ} {s : Lab.Stencil σ F}
    (a : Dial x U F m d s) (t : Stamp (x.machine m))
    (H : Heart) (f : AF (bill x U F m).reader.heart.C H.C) where
  via : AF (bill x U F m).reader.heart.C H.C
  lit : via.Scales 1
  reel : Reel (Pole.log (Pole.mk (x := x) (U := U) (F := F) (m := m) (H := H) a via))
    ((off x U F m a t).post f.inRoll)

namespace Knock

variable {a : Dial x U F m d s} {t : Stamp (x.machine m)}
variable {f : AF (bill x U F m).reader.heart.C H.C}

abbrev pole (k : Knock x U F m a t H f) : Pole x U F m d s H :=
  ⟨a,k.via⟩

/-- Local receipt has no coefficient change by the stamping. -/
abbrev localReel (r : Reel (off x U F m a (bill x U F m).stamp)
    (off x U F m a t)) (h : f.Scales 1) :
    Knock x U F m a t H f where
  via := f
  lit := h
  reel := r.post f.inRoll

abbrev same (h : f.Scales 1) : Knock x U F m a (bill x U F m).stamp H f where
  via := f
  lit := h
  reel := Reel.refl _

end Knock

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
