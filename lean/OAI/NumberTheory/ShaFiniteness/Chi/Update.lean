module

public import OAI.NumberTheory.ShaFiniteness.Chi.Shield
public import OAI.NumberTheory.ShaFiniteness.FS.Flow
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Part

/-!
# Effect of a one-round update
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Chi
open Tower

variable {H : Stage} {M : H.Motion} {T : Tower M}
variable (F : T.Flow)

/-- Act on a lattice, protecting U, paying d elsewhere. -/
def update (N : T.Lat) (U : T.Sub) (d : ℝ) := U.part N (F.shift d N)

def Steady (N : T.Lat) : Prop := ∀ ⦃d : ℝ⦄, 0 ≤ d → F.shift d N ≤ N

variable {N K R : T.Lat} {A U V : T.Sub} {d : ℝ}

lemma sends_update {g : T ⟶ₜ T} (c : ∀ d, Commute g (F.act d))
    (h : g.Sends N K) (h' : g.Carries U V) :
    g.Sends (update F N U d) (update F K V d) := by
  apply h'.part h
  intro x hx
  rw [F.mem_shift, ← Hom.mul_apply, ← (c _).eq, Hom.mul_apply]
  exact h hx

variable {F}

lemma update_le (h : Steady F N) (hd : 0 ≤ d) : update F N U d ≤ N :=
  U.part_le (h hd)

lemma Steady.update (h : Steady F N) (hu : F.Stable U) (d : ℝ) :
    Steady F (update F N U d) :=
  fun e he => F.shift_le.mpr (sends_update F
    (fun f => by unfold Commute SemiconjBy; rw [← F.add, ← F.add, add_comm])
    (F.shift_le.mp (h he)) (hu e))

lemma weighted_self (N : T.Lat) (A : T.Sub) : Weighted N A N where
  lower _ _ := id
  upper _ hx := ⟨0,A.sg.zero_mem,N.zero_mem,by rwa [sub_zero]⟩

lemma Weighted.stay (h : Weighted N A R) (hu : A ≤ U)
    (hs : Steady F N) (hd : 0 ≤ d) : Weighted (update F N U d) A R where
  lower _ hx hx' := Sub.mem_part_of_mem (h.lower hx hx') (hu hx)
  upper _ hx := by
    obtain ⟨a,ha,hb,hc⟩ := h.upper (update_le hs hd hx)
    exact ⟨a,ha,Sub.mem_part_of_mem hb (hu ha),hc⟩

lemma Weighted.shift (h : Weighted N A R) (ha : F.Stable A) (d : ℝ) :
    Weighted (F.shift d N) A (F.shift d R) where
  lower _ hx hx' := h.lower (ha _ hx) hx'
  upper {x} hx := by
    obtain ⟨x,rfl⟩ := F.act_surjective d x
    obtain ⟨a,h₁,h₂,h₃⟩ := h.upper ((F.act_mem_shift ..).mp hx)
    exact ⟨_,ha d h₁,F.sends_shift d _ h₂,by rw [← map_sub]; exact F.sends_shift d _ h₃⟩

lemma Weighted.pay (h : Weighted N A R) (ha : F.Stable A) (hu : U ≤ A) (d : ℝ) :
    Weighted (update F N U d) A (F.shift d R) where
  lower _ hx hx' := U.le_part _ _ ((h.shift ha d).lower hx hx')
  upper _ hstart := by
    obtain ⟨x,⟨hn,hx⟩,y,hy,rfl⟩ := Sub.mem_part.mp hstart
    obtain ⟨a,h₁,h₂,h₃⟩ := (h.shift ha d).upper hy
    exact ⟨x+a, A.sg.add_mem (hu hx) h₁,
      Sub.mem_part.mpr ⟨x, ⟨hn,hx⟩, a,h₂,rfl⟩, by simpa⟩


/-- Agreement across one branch. No stability requirements on the first lattice. -/
structure Matches (F : T.Flow) (g : T ⟶ₜ T) (N K : T.Lat) : Prop where
  comm d : Commute g (F.act d)
  sends : g.Sends N K
  back : g.Sends K N
  steady : Steady F K

namespace Matches
variable {g : T ⟶ₜ T} (m : Matches F g N K)
include m

lemma both (h : g.Carries U V) (h' : g.Carries V U) (s : F.Stable V) (d) :
    Matches F g (update F N U d) (update F K V d) where
  comm := m.comm
  sends := sends_update F m.comm m.sends h
  back := sends_update F m.comm m.back h'
  steady := m.steady.update s d

lemma skip (h : ∀ x, g x ∈ U) (hd : 0 ≤ d) :
    Matches F g (update F N U d) K where
  comm := m.comm
  sends := by
    intro x hx
    apply update_le (U := U) m.steady hd
    exact sends_update F m.comm m.sends (fun _ _ => h _) hx
  back := fun _ hx => Sub.mem_part_of_mem (m.back hx) (h _)
  steady := m.steady

end Matches
end Chi
end OAI.NumberTheory.ShaFiniteness
