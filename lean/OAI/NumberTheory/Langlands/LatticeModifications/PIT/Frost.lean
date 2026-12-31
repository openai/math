module

public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Movement
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase

/-! Tests at full aperture absolute rates. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac Topology

variable {I : Type} (s : Station I)

/-- Bounded marked family; width needn't stay away from zero. -/
def Station.Subzero (A : I → Tokens) (m : I → Marker) : Prop :=
  ∃ R : ℝ, ∀ᶠ i in s.U.f, TestWord s.F (s.K i) R (A i) (m i)

lemma Mark.subzero {s} {x} {A : I → Tokens} {m} (h : Mark s x A m) : s.Subzero A m :=
  let ⟨R,_,_,t⟩ := h.test; ⟨R,t.mono fun _ z => z.1⟩

/-- Absolute mint damage vanishes even on bounded marked families. -/
def Glacial {M : Machine I} (p : Lamps M) : Prop :=
  ∀ {A m}, s.Subzero A m → ∀ {r : ∀ i, Slip M i}, Auth s A r →
    Tendsto (fun i => (p i).factor * len _ ((p i).eye.map ((r i).map (A i))).ker.obj /
      s.unit m i) s.U.f (𝓝 0) ∧
    Tendsto (fun i => (p i).factor * len _ ((p i).eye.map ((r i).map (A i))).range.quot /
      s.unit m i) s.U.f (𝓝 0)

/-- Agreement at marker rate and given aperture factors. -/
def Station.Melts (factor : I → ℝ) (m : I → Marker)
    {L : I → Type*} [∀ i, Lattice (L i)] [∀ i, Ranked (L i)]
    (A B : ∀ i, L i) : Prop :=
  Tendsto (fun i => factor i * gap (A i) (B i) / s.unit m i) s.U.f (𝓝 0) ∧
  Tendsto (fun i => factor i * gap (B i) (A i) / s.unit m i) s.U.f (𝓝 0)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
