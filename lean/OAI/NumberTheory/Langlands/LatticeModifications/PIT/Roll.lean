module

import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reckon

/-!
# Rolls of marked words

Flexible varying term lists (may be empty).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type} {J : I → Type}

def Picks {X : I → Type} (U : UFrame I) (x : ∀ i, J i → X i) (a : ∀ i, X i) :=
  ∀ᶠ i in U.f, ∃ j, x i j = a i

/-- An array of marked words, on the indicated width.
Spare fallback picks allowed for empty years. -/
def Roll (s : Station I) (x : Qty) (A : ∀ i, J i → Tokens) (m : ∀ i, J i → Marker) :=
  ∀ B k, Picks s.U (fun i j => (A i j, m i j)) (fun i => (B i,k i)) →
    Mark s x B k ∧ RoleSpare s.U B

variable {s : Station I} {x : Qty} {M : Machine I}

def Batch.words (a : Batch M.N) (i) (j) := PIT.word ((a i).term j)

structure Floats (s : Station I) (x : Qty)
    {a : Batch M.N} (m : Stamping a) : Prop extends Shoal s x a where
  white : s.F.White x
  valid : Stamping.Valid s m
  bound : ∃ c, ∀ᶠ i in s.U.f, Stamping.mass s m i ≤ c

theorem Floats.swarm {a : Batch M.N} {m : Stamping a} (h : Floats s x m) :
    Swarm s x a where
  toShoal := h.toShoal
  white := h.white
  markers := by
    obtain ⟨c,u⟩ := h.bound
    exact ⟨c,(h.valid.and u).mono fun i p => ⟨m i,p⟩⟩

theorem Swarm.floats {a : Batch M.N} (h : Swarm s x a) :
    ∃ m : Stamping a, Floats s x m := by
  obtain ⟨c,u⟩ := h.markers
  obtain ⟨m,v⟩ := s.U.eventually_exists.mp u
  exact ⟨m, h.toShoal,h.white,v.mono fun _ => And.left, c,v.mono fun _ => And.right⟩

theorem Near.congr_width {y z : I → Qty} (h : Near s y x) (e : y =ᶠ[s.U.f] z) :
    Near s z x where
  supports := h.supports
  current := by filter_upwards [e,h.current] with i e h; rw [← e]; exact h
  le := by filter_upwards [e,h.le] with i e h; rw [← e]; exact h
  upper c ε p := by filter_upwards [e,h.upper c ε p] with i e h; rw [← e]; exact h

theorem Floats.roll {a : Batch M.N} {m : Stamping a}
    (h : Floats s x m) (g : s.Adjusted) : Roll s x a.words m := by
  intro B k e
  have sub : ∀ᶠ i in s.U.f, B i ⊆ a.use i := by
    filter_upwards [e] with i ⟨j,h⟩
    rw [← (Prod.mk.inj h).1]
    exact a.subset_use ..
  have sp := h.spare.mono sub
  obtain ⟨_,u,v⟩ := h.width
  refine ⟨⟨h.white,u.congr_width ?_,h.allowed.mono sub,?_,?_,g.trim _ sp⟩,sp⟩
  · filter_upwards [v,e] with i v ⟨j,e⟩
    rw [← (Prod.mk.inj e).1]
    exact (v j).2.symm
  · filter_upwards [h.valid,e] with i v ⟨j,e⟩
    rw [← (Prod.mk.inj e).1,← (Prod.mk.inj e).2]
    exact ⟨(v j).1,(v j).2.1⟩
  · filter_upwards [h.valid,e] with i v ⟨j,e⟩
    rw [← (Prod.mk.inj e).2]
    exact (v j).2.2

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
