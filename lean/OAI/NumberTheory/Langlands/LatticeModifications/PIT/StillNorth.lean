module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Front

/-!
# Native annual test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Topology Supply

variable {I : Type} {M : Machine I}

namespace Front

def radius (j : ℕ) : ℝ := j + 1
def micro (j : ℕ) : ℝ := 1 / radius j

theorem radius_pos (j) : 0 < radius j := by unfold radius; positivity
theorem micro_pos (j) : 0 < micro j := div_pos one_pos (radius_pos j)

theorem tune (R ε : ℝ) (pos : 0 < ε) : ∃ j, R ≤ radius j ∧ micro j ≤ ε := by
  obtain ⟨j,h⟩ := exists_nat_gt (max R (1/ε))
  have z : max R (1/ε) ≤ radius j := h.le.trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨j,(le_max_left ..).trans z,(div_le_iff₀' (radius_pos _)).mpr
    ((div_le_iff₀ pos).mp ((le_max_right ..).trans z))⟩

variable {s : Station I} {P : Dew M}

def join (f g : Front s P) : Front s P where
  clears j i _ u := f.clears j i u ∧ g.clears j i u
  gust h p j := ((f.gust h p j).and (g.gust h p j)).mono fun _ w => w.1.and w.2

end Front

def Station.nowcastWild (s : Station I) : Station I where
  U := s.U
  F := s.F
  K := s.K
  s := s.s

variable {s : Station I} {P : Dew M}

theorem Bud.mark {x Y m} (h : Bud s x Y m) : Mark s.nowcastWild x Y m where
  white := h.white
  width := ⟨h.width.supports,h.width.current,h.width.le,fun j ε p =>
    (tendsto_pi_nhds.mp h.width.tendsto j).eventually
      (ge_mem_nhds (by
        change x j < x j + 0 + ε
        simpa))⟩
  allowed := h.allowed
  marked := h.marked
  gate := .of_forall fun _ _ => Nat.zero_le _
  trim := trivial

namespace Front

def Polar (s : Station I) (P : Dew M) (v : Viewer M) :=
  Calm s v.lamp ∧
  ∀ x Y m g, Bud s x Y m → P m Y g → patientDew s v m Y g

variable {v : Viewer M}

def Polar.front (p : Polar s P v) : Front s P where
  clears j i _ u := Mild s v.lamp i (radius j) (micro j) (u (v.mask i))
  gust {x Y m g} tx d j := by
    have pool : ∀ r > 0, ∀ᶠ n in atTop, Pool s (m n) (Y n) r :=
      pool_shrinking (s := s.nowcastWild) (d.mono fun _ h => ⟨h.1.mark,h.1.width.tendsto⟩) tx
    exact p.1.patient (g := fun n => Pulse.coin (g n) v) pool
      (d.mono fun _ h => p.2 _ _ _ _ h.1 h.2) _ _ (radius_pos _) (micro_pos _)

theorem Polar.vacant (p : Polar s P v) {Y} {g : Pulse M Y}
    (h : ∀ j, ∀ᶠ i in s.U.f, p.front.clears j i (g i)) :
    Vacant s v.lamp (Pulse.coin g v) := by
  apply Still.vacant
  intro R ε _ hz
  obtain ⟨j,r,b⟩ := tune R ε hz
  exact (h j).mono fun _ w => Mild.mono w r b

end Front

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
