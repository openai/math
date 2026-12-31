module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Spins

/-! # Positive step and boundedness -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG _root_.OAI.NumberTheory.Langlands.Witt Lat Matrix Hasse

variable {p n : ℕ} [Fact p.Prime] {A B : Type}
  [CommRing A] [ZeroCast A p] [PerfectRing A p]
  [CommRing B] [ZeroCast B p] [PerfectRing B p]
  {g h : MatUnit n (Ghost p A)} {L M : Lat p n A}

/-- The positive action on lattices (inverse to the g-step). -/
def ahead (g : MatUnit n (Ghost p A)) (L : Lat p n A) :=
  (Lat.gauge g⁻¹ L).map (pfrobPow A p 1)

variable (g L)

lemma reach_ahead : reach g (ahead g L) 1 = L := by
  rw [reach_one, ahead, ← Lat.map_comp, ← pfrobPow_add, neg_add_cancel, pfrobPow_zero,
    Lat.map_id, ← Lat.gauge_mul, mul_inv_cancel, Lat.gauge_one]

lemma ahead_reach : ahead g (reach g L 1) = L := by
  rw [ahead, reach_one, ← Lat.gauge_mul, inv_mul_cancel, Lat.gauge_one,
    ← Lat.map_comp, ← pfrobPow_add, add_neg_cancel, pfrobPow_zero, Lat.map_id]

lemma ahead_iff : M = ahead g L ↔ reach g M 1 = L :=
  ⟨by rintro rfl; rw [reach_ahead], fun e => by rw [← e, ahead_reach]⟩

lemma ahead_turn (k) :
    Lat.gauge k (ahead g L) = ahead (turn k g) (Lat.gauge k L) := by
  rw [ahead_iff, ← show Lat.gauge k (reach g (ahead g L) 1) =
      reach (turn k g) (Lat.gauge k (ahead g L)) 1 from (turn_arrow _ _ k _).gauge_N,
      reach_ahead]

lemma map_reach (i) (f : A →+* B) :
    (reach g L i).map f = reach (matMap f g) (L.map f) i := by
  rw [reach, Pair.map_N, map_pair]; rfl

lemma map_ahead (f : A →+* B) :
    (ahead g L).map f = ahead (matMap f g) (L.map f) := by
  rw [ahead_iff, ← map_reach, reach_ahead]

variable {L} {u : ℕ}

lemma reach_within (i) (e : Within u L M) :
    Within u (reach g L i) (reach g M i) := by
  rw [reach_def, reach_def]
  exact (e.map (Lat.shrinkHom_map _)).map (Lat.shrinkHom_gauge _)

variable {g}

lemma reach_bound (e : Within u L (ahead g L)) (i) :
    Within (i*u) L (reach g L i) := by
  have one := reach_within g 1 e.symm
  rw [reach_ahead] at one
  induction i with
  | zero => rw [reach_zero]
  | succ i ih =>
    rw [reach_succ, Nat.succ_mul, add_comm]
    exact one.trans (reach_within g 1 ih)

/-- A simple sufficient bound for the margin. -/
lemma reach_margin (e : Within u L (ahead g L)) (D b) (hb : D*u + 2 ≤ b) :
    (pair g L D).Margin b := by
  have bd := reach_bound e D
  refine ⟨by omega, ?_, ?_⟩
  · exact ((shrinkBy_le_iff ..).mp bd.forward).trans (shrinkBy_anti _ (by omega))
  · exact (shrinkBy_anti (reach g L D) (show 1 + ↑(D*u) ≤ _ by omega)).trans
      (by dsimp only; rw [shrinkBy_add]; exact shrinkBy_mono _ bd.backward)

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
