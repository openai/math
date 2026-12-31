module

public import OAI.NumberTheory.Langlands.NFlag.Cross

/-! # Sup distance bounds -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.NFlag

variable {L : Type*} [Lattice L] [BoundedOrder L] {n : ℕ}

namespace Close

variable {F G H : NFlag n L} {k l : ℕ}

theorem refl (F : NFlag n L) (k) : Close F F k :=
  ⟨fun _ => F.anti (Nat.le_add_right ..), fun _ => F.anti (Nat.le_add_right ..)⟩

theorem symm (h : Close F G k) : Close G F k := ⟨h.2, h.1⟩

theorem mono (h : Close F G k) (hk : k ≤ l) : Close F G l :=
  ⟨fun _ => (F.anti (Nat.add_le_add_left hk _)).trans (h.1 _),
   fun _ => (G.anti (Nat.add_le_add_left hk _)).trans (h.2 _)⟩

theorem trans (h : Close F G k) (g : Close G H l) : Close F H (k+l) := by
  constructor
  · intro i; rw [Nat.add_comm k, ← Nat.add_assoc]; exact (h.1 _).trans (g.1 _)
  · intro i; rw [← Nat.add_assoc]; exact (g.2 _).trans (h.2 _)

theorem map {L' : Type*} [Lattice L'] [BoundedOrder L']
    (h : Close F G k) {F' G' : NFlag n L'} {f : L → L'} (hf : Monotone f)
    (hF : ∀ i, f (F.ge i) = F'.ge i)
    (hG : ∀ i, f (G.ge i) = G'.ge i) :
    Close F' G' k := by
  constructor
  · intro i; rw [← hF, ← hG]; exact hf (h.1 _)
  · intro i; rw [← hF, ← hG]; exact hf (h.2 _)

end Close

end OAI.NumberTheory.Langlands.NFlag
