module

public import OAI.NumberTheory.Langlands.LMS.Family

/-!
# Determination by distances: API

See P1 realization Q:determine.
-/

@[expose] public section

open Filter Topology
namespace OAI.NumberTheory.Langlands.LMS

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {ι : Type v}

def ReadDist {S : ι → LMS C} (P : (ι → ℝ) → Prop) (F : Family S) : Prop :=
  ∀ ⦃A⦄ ⦃x y : ∀ i, S i A⦄, F.has x → F.has y → P (fun i => dist (x i) (y i))

structure Readable (P : (ι → ℝ) → Prop) : Prop where
  const (c : ℝ) : P (fun _ => c)
  op (f : ℝ × ℝ → ℝ) (hf : Continuous f) {x y} :
    P x → P y → P (fun i => f (x i, y i))
  lim {x : ℕ → ι → ℝ} {y} :
    (∀ n, P (x n)) → (∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i))) → P y

class FamilyTheory : Prop where
  extend {C : Ac.{u}} [Tensor C] [Rows C] {ι : Type v} {S : ι → LMS C} (F : Family S)
    (P : (ι → ℝ) → Prop) (hr : Readable P) (hd : ReadDist P F) :
    ∃ G : Family S, F ≤ G ∧ G.Full ∧ ReadDist P G ∧
      ∀ ⦃A⦄ ⦃x : ∀ i, S i A⦄, G.has x → P (fun i => rk (x i))

class RelTheory : Prop where
  extend {C : Ac.{u}} [Tensor C] [Rows C] {S T : LMS C} (F : Rel S T) (h : F.Isometric) :
    ∃ G : Rel S T, F ≤ G ∧ G.Isometric ∧ G.AllClosed
  embedding {C : Ac.{u}} [Tensor C] [Rows C] {S T : LMS C} (F : Rel S T) (h : F.Isometric)
      (gen : S.Generates fun x => ∃ y, F.has x y) :
    ∃! g : S.Embedding T, ∀ ⦃A⦄ ⦃x : S A⦄ ⦃y : T A⦄, F.has x y → g x = y

end OAI.NumberTheory.Langlands.LMS
