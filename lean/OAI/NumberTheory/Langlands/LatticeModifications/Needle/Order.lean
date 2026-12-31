module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Announce
public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Kernel
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.HarnessZip
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Key.Harness
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Overrun

/-!
# Stamping from passive solutions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K] {m : Mill K Badge}

structure Platen (m : Mill K Badge) extends Swap m where
  key : Key toSwap.issue

structure Award (ρ : K → ℝ) (t : Request m) (r : Platen m) : Prop where
  valid : r.issue.Valid t.stock
  light : r.issue.Light ρ t.stock
  good : r.key.Good t.stock
  new {j} : j ∈ t.stock.powerset → j ∉ t.old →
    Pin.Reaches ρ (t.send j) (r.key.pin {j} j)
  keeps : r.Keeps t.old
  noTest {A j} : A ⊆ t.stock.powerset → j ∈ A → j ∈ t.old → r.key.e A j = aid _

variable {B : Bench} {H : Heart} {G : TFun K B.N}
    {g : Chart m G} {ρ : K → ℝ} {t : Request m}

def Repair.platen (r : Repair g) : Platen m := ⟨r.toSwap,r.key⟩

theorem stamp {e : B.Eye H}
    {r : Repair g}
    (a : Award ρ t r.platen)
    (q : (r.serve g).Quotient t.stock)
    (m : r.mill.Valid t.stock)
    (k : r.select.Good t.stock)
    (plate : ∀ c : Cell Badge, c.Fits t.stock →
        Plate e (r.select.test c) (r.slice c))
    (again : r.Again t.stock t.old)
    (same : ∀ F, F ⊆ t.stock → F.powerset ⊆ t.old → Weave.Same F r.weave g.weave)
    (shop : Shop e G ρ) :
    Replaced e ρ t r where
  valid := a.valid
  light := a.light
  good := a.good
  new := a.new
  keeps := a.keeps
  noTest := a.noTest
  quotient := q
  strict := harness k (fun _ h => (plate _ h).kills)
    { toValid := m
      split := fun h => (plate _ h).split
      complex := fun h => (Key.test_zero.mp (plate _ h).kills).1 }
    (fun _ h => (plate _ h).factor shop.faithful)
  weight _ h := (shop.rank _).trans (a.light _ h)
  slack := by
    intro c h
    exact (Key.overrun e k h).trans_eq
      (congrArg (· + _) (plate c h).rank.symm)
  after h := (plate _ h).after
  again := again
  same := same _

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
