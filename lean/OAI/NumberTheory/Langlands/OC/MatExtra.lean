module

public import OAI.NumberTheory.Langlands.OC.Mat

/-!
# Limits of bounded families along coordinate scales

# Register space (Paper 1 existence)

# More coordinate-scale matrices
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


namespace Scale

variable (s : Scale)

lemma lim_eq {f : s.ι → ℝ} {x : ℝ} (h : Tendsto f s.U (𝓝 x)) : s.lim f = x :=
  h.limUnder_eq

lemma tendsto_lim {f : s.ι → ℝ} (h : ∃ C : ℝ, ∀ᶠ i in s.U, |f i| ≤ C) :
    Tendsto f s.U (𝓝 (s.lim f)) := by
  obtain ⟨C,h⟩ := h
  have hmem : Set.Icc (-C) C ∈ s.U.map f :=
    h.mono fun i hi ↦ abs_le.mp hi
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  exact tendsto_nhds_limUnder ⟨x, hx⟩

end Scale
end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.OC


abbrev Space.reg (s : Scale) : Space s where
  grade := 1
  basis i := Fin (s.K i)
  bound := ⟨1, .of_forall <| by simp⟩

end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.OC


namespace Mat

variable {s : Scale} {R : Type}

def scalar (x : s.ι → R) : Mat (.unit s) (.unit s) R :=
  fun i ↦ Matrix.of fun _ _ ↦ x i

theorem scalar_apply (x : s.ι → R) (i y z) : scalar x i y z = x i := rfl

variable [Zero R] [One R]

def inl (X Y : Space s) : Mat X (X.bip Y) R :=
  ofFn fun _ x ↦ .inl x

def inr (X Y : Space s) : Mat Y (X.bip Y) R :=
  ofFn fun _ y ↦ .inr y

def fst (X Y : Space s) : Mat (X.bip Y) X R :=
  transpose (inl X Y)

def snd (X Y : Space s) : Mat (X.bip Y) Y R :=
  transpose (inr X Y)

end Mat

end OAI.NumberTheory.Langlands.OC
