module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Disk.Shift

/-! Tensor height γ (det:seminorm). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Forms CategoryTheory Filter Topology
open scoped RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal


variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Stand n H}
  {k : Type} [Field k] [Points k]

variable {C : Type*} (D : C → Disk k S)

/-- A system of carriers. -/
structure System : Prop where
  valid (X) : (D X).Valid
  combine (X Y) : ∃ Z, (∃ f, (D X).Moves (D Z) f) ∧ ∃ g, (D Y).Moves (D Z) g
  anchor : ∃ X, (D X).Anchored

def prices (t : Tens n H) : Set ℝ := {y | ∃ X, (D X).Anchored ∧ y = (D X).cost t}

open Classical in
@[no_expose] def height : Seminorm ℝ (Tens n H) :=
  if h : ∃ p : Seminorm ℝ (Tens n H), ∀ t, IsGLB (prices D t) (p t) then h.choose else 0

namespace System

open Analysis.Langlands

variable {D} [Points.HeightAPI k] (h : System D)
include h

theorem glb (t) : IsGLB (prices D t) (height D t) := by
  suffices hp : ∃ p : Seminorm ℝ (Tens n H), ∀ t, IsGLB (prices D t) (p t) by
    rw [height, dite_eq_left hp]
    exact hp.choose_spec t
  apply inf_seminorm
  · obtain ⟨X,a⟩ := h.anchor
    exact fun _ => ⟨_,X,a,rfl⟩
  · rintro _ _ ⟨X,_,rfl⟩
    exact apply_nonneg _ _
  · rintro s t _ _ ⟨X,a,rfl⟩ ⟨Y,b,rfl⟩
    obtain ⟨Z,⟨f,hf⟩,g,hg⟩ := h.combine X Y
    refine ⟨_,⟨Z,hf.shift.anchored (h.valid X) (h.valid Z) a,rfl⟩,?_⟩
    exact (map_add_le_add _ _ _).trans (add_le_add (hf.cost (h.valid X) (h.valid Z) a _)
      (hg.cost (h.valid Y) (h.valid Z) b _))
  · rintro c t _ ⟨X,a,rfl⟩
    exact ⟨X,a,(map_smul_eq_mul _ _ _).symm⟩

theorem norm (t) : height D t ≤ ‖t‖ := by
  obtain ⟨X,a⟩ := h.anchor
  exact ((h.glb t).1 ⟨X,a,rfl⟩).trans ((h.valid X).cost_le t)

theorem continuous : Continuous (height D) :=
  Seminorm.continuous_of_le (q := normSeminorm ..) continuous_norm h.norm

theorem trace [CompleteSpace H] (Q : QuatStr H) (t) :
    ∑ i, |(wtT Q t).1 i| ≤ height D t := by
  apply (h.glb t).2
  rintro _ ⟨X,a,rfl⟩
  simp_rw [← (h.valid X).trace_j a Q]
  exact (h.valid X).trace_le _

theorem shift {F : Legs n H →L[ℝ] Legs n H} {r B}
    (s : ∀ X, ∃ Y f, (D X).Shift (D Y) F r B f) (t) :
    height D (PSquare.map F t) ≤ B * height D t := by
  have pos : 0 < B :=
    let ⟨X,_⟩ := h.anchor
    let ⟨_,_,e⟩ := s X
    e.pos
  rw [← div_le_iff₀' pos]
  apply (h.glb t).2
  rintro _ ⟨X,a,rfl⟩
  rw [div_le_iff₀' pos]
  obtain ⟨Y,f,e⟩ := s X
  exact ((h.glb _).1 ⟨Y,e.anchored (h.valid X) (h.valid Y) a,rfl⟩).trans
    (e.cost (h.valid X) (h.valid Y) a t)

end System
end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
