module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Seated
public import OAI.NumberTheory.EllipticRank.Ambient.Delivered

/-!
# Seated delivery
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits Square NSA
set_option synthInstance.maxSize 4096

def Roster : Prop :=
  ∃ K0 : ℝ, 10^12 ≤ K0 ∧ ∀ s : Soundstage,
    s.K0 = ★(K0) → ★[k := s.k](∃ i : k.K, i^2 = -1) →
    ∃ (z : Playhouse) (b : Showpiece z),
      z.sound = s ∧ b.Premiere ∧ Gauges (b.plates .mid .big) ∧ (b.plates .mid .big).Seated

end OAI.NumberTheory.EllipticRank.Casting
