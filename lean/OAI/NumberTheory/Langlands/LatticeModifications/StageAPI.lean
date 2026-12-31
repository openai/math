module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.JoinJobs
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Stage

/-!
# Sweep and Blade API
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Rates EN
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable [VelocityKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

lemma Vocalist.fused (q : Vocalist R p C) : q.vox.Fused := by
  intro A B
  refine ⟨q.rep.tensIso A B, fun x y => ?_⟩
  change (q.rep.fiber.tensIso A B).sub (x.tensor y) = _
  rw [q.rep.fiber_tensIso]; rfl

lemma Fleet.Rigorous.fused {f : Fleet R p} (hf : f.Rigorous) {D : Vox R p C}
    (h : f.has D) : D.Fused := by
  obtain ⟨q,_,rfl⟩ := hf.member h
  exact q.fused

variable [LMS.CompletionTheory.{0}]

def Fleet.Runs (f : Fleet R p) : Prop :=
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
    f.has D → ∃ q : Vocalist R p C, q.vox = D ∧ q.Valid ∧ q.vocal.Runs q.choir

def Fleet.Lights (f : Fleet R p) (r : Screen R p) : Prop :=
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {D : Vox R p C} {S V H Z b}, r.admits D S V H Z b →
      f.has D ∧ ∃ q : Vocalist R p C, q.vox = D ∧ q.Valid ∧ q.vocal.Lights q.choir S V H Z b

universe u

class Rates.StageAPI [GenericKit.{0}] [VelocityKit.{0}] [LMS.CompletionTheory.{0}] : Prop where
  sweep {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p} :
    f.Rigorous → f.Runs → Fleet.SweepLaw.{u} f
  blade {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p} {r : Screen R p} :
    f.Rigorous → f.Lights r → Screen.Blades.{u} r

end OAI.NumberTheory.Langlands.LatticeModifications
