module

public import OAI.NumberTheory.Langlands.LatticeModifications.ButtonsSunray
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab

/-!
# Arbitrary bare closed fan
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply PIT

namespace PIT

/-- Bare ray specification with explicit degrees (usually given by
sum of slot dimensions), and zero-origin stencil. -/
structure Daylot (σ : Type) where
  ray : σ → Qty
  degree : σ → ℕ

namespace Daylot

variable {σ : Type} (L : Daylot σ)

structure Ok (F : Face) (s : ℕ → ℕ) : Prop where
  sun (a) : F.Sunray (L.ray a)
  height (a) : (L.ray a).height s = L.degree a

theorem Ok.mono {L : Daylot σ} {F G : Face} {s : ℕ → ℕ} (h : L.Ok F s) (i : F ⊆ G) :
    L.Ok G s :=
  ⟨fun a => (h.sun a).mono i,h.height⟩

@[instance_reducible]
def stencil (F : Face) : Lab.Stencil σ F :=
  ⟨0,fun a => F.pack (L.ray a)⟩

end Daylot

end PIT

namespace Supply.Face

def rays (A : Face) (a : A) : Qty :=
  Pi.single a.1 1

def degrees (A : Face) (s : ℕ → ℕ) (a : A) :=
  s a.1.1

def window (A F : Face) : Lab.Stencil A F :=
  ⟨0, fun a => F.pack (A.rays a)⟩

variable {A : Face}

lemma sun_rays (A : Face) (a : A) : A.Sunray (A.rays a) := by
  constructor
  · intro c h
    rw [rays, Pi.single_eq_of_ne (by rintro rfl; exact h a.property)]
  · intro c
    change (0:ℚ) ≤ _
    rw [rays,Pi.single_apply]
    split <;> norm_num
  · intro h
    have := congrFun h a.1
    simp [rays] at this

lemma degrees_eq (A : Face) (s : ℕ → ℕ) (a : A) :
    (A.rays a).height s = A.degrees s a := by
  have : (A.rays a).lit = {a.1.1} := by
    ext i
    rw [Qty.mem_lit (A.sun_rays a).supports, Finset.mem_singleton]
    refine ⟨?_, fun h => ⟨a.1.2, by simp [rays,h]⟩⟩
    rintro ⟨k,h⟩
    rw [rays,Pi.single_apply] at h
    split at h
    · exact congrArg Prod.fst ‹(i,k) = a.1›
    · exact (lt_irrefl _ h).elim
  simp [degrees,Qty.height,this]

@[instance_reducible]
def daylot (A : Face) (s : ℕ → ℕ) : Daylot A :=
  ⟨A.rays,A.degrees s⟩

theorem daylot_ok {F : Face} {s : ℕ → ℕ} (inc : A ⊆ F) :
    (A.daylot s).Ok F s :=
  ⟨fun a => (A.sun_rays a).mono inc,A.degrees_eq s⟩

end Supply.Face
end OAI.NumberTheory.Langlands.LatticeModifications

