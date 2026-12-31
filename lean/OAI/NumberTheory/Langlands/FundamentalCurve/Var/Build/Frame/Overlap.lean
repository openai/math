module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Curtain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Overlay


/-!
# Two-parcel meet on a frame
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable {α β : Type} [Fintype α] [Fintype β]

namespace Frame
variable (F : Frame T α β)

variable {σ τ υ : Type} (e : σ ⊕ τ ⊕ υ ≃ β)

private def color (j : β) : Option Bool :=
  Sum.elim (fun _ ↦ none) (Sum.elim (fun _ ↦ some false) (fun _ ↦ some true)) (e.symm j)

omit [Fintype β] in
private lemma parts :
    part (color e) none = Set.range (e ∘ Sum.inl) ∧
    part (color e) (some false) = Set.range (e ∘ Sum.inr ∘ Sum.inl) ∧
    part (color e) (some true) = Set.range (e ∘ Sum.inr ∘ Sum.inr) := by
  refine ⟨?_,?_,?_⟩ <;> ext j <;>
    obtain ⟨j|j|j,rfl⟩ := e.surjective j <;> simp [part,color]

def Away : Prop :=
  ∀ j l k, F.p (e (.inr (.inl j))) k ≠ 0 → F.p (e (.inr (.inr l))) k = 0

private lemma distinct (h : F.Away e) : Distinct F.p (color e) := by
  intro j j' k
  obtain ⟨j|j|j,rfl⟩ := e.surjective j <;>
    obtain ⟨j'|j'|j',rfl⟩ := e.surjective j' <;> simp [color]
  · exact h j j' k
  · exact not_imp_comm.mp (h j' j k)

variable [Ready t] [Serre.Available.{0}] {X : World R clock}
  {b : Board T.d (α ⊕ β) X} [Fintype σ] [Fintype τ] [Fintype υ]

lemma overlap (g : b.Good F.plan) (h : F.Away e)
    {r : Rule T.d (α ⊕ β)} (s : r.On (zone ∅ (Set.range (e ∘ Sum.inr ∘ Sum.inr)))) :
    let A := curtain (F.chip ∘ e ∘ Sum.inl) Sum.inl (Sum.inr ∘ e ∘ Sum.inl)
    let B := curtain (F.chip ∘ e ∘ Sum.inr ∘ Sum.inl)
      Sum.inl (Sum.inr ∘ e ∘ Sum.inr ∘ Sum.inl)
    let C := curtain (F.chip ∘ e ∘ Sum.inr ∘ Sum.inr)
      Sum.inl (Sum.inr ∘ e ∘ Sum.inr ∘ Sum.inr)
    b.eval (curtain F.chip Sum.inl Sum.inr ⊓ r) =
      b.eval (A ⊓ B) ⊓ b.eval (A ⊓ (C ⊓ r)) := by
  let f : Bool → Rule T.d (α ⊕ β) := fun a ↦ if a then r else ⊤
  obtain ⟨u,v,w⟩ := parts e
  have os l : (f l).On (zone ∅ (part (color e) (some l))) := by
    cases l
    · exact Rule.On.top
    · rw [w]; exact s
  have m := (F.shelter g).overlay _ f (F.distinct e h) os
  have boo : Finset.univ = ({false,true} : Finset Bool) := by decide
  simp [joint, solo, boo, f, F.fence_range _ _ u,
    F.fence_range _ _ v, F.fence_range _ _ w, F.wall_eq] at m
  exact m

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
