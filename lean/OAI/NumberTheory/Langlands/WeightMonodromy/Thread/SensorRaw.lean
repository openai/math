module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Panel
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Model
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Codec
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Replica

/-!
# Panels as raw presentations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

def slotCode (L : Lab finiteKit) (n : ℕ) :
    (Fin (reps n) → L) ≃ (register (replica L)).Raw n :=
  enc (replica L) n

variable {K : Type} [Field K] {T : Thermal K} {L : Lab finiteKit}

/-- Run a sheet on each replica copy of the label. -/
def tile (L : Lab finiteKit) (n : ℕ) (s : Sheet Space (L → K)) :
    Sheet Space ((register (replica L)).Raw n → K) :=
  ∏ j : Fin (reps n), s.map (fun v x => v ((slotCode L n).symm x j))

namespace Panel

/-- Symmetric raw presentation, after paying for both endpoints
by their respective panel funds. -/
def raw (x : Panel T L) : T.Raw (register (replica L)) :=
  .pair (fun i t => (tile L i.n (x.draw i.b t)).shift (-(i.N * x.fund)))

def pt (x : Panel T L) (M : Model T) := M.pt x.raw

/-- Admissible and centered. -/
structure Valid (x : Panel T L) (M : Model T) : Prop where
  good : x.raw.Good
  rank : rk (x.pt M) = 0
  centered : M.sys.Centered (x.pt M)

end Panel
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
