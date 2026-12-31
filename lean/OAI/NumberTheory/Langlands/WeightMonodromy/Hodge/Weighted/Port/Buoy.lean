module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Port
public import OAI.NumberTheory.Langlands.FinPlace.Selection
public import OAI.NumberTheory.Langlands.FinPlace.SparseContact

/-!
# Buoys: selecting labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Whirl Sight Sparse Restr Real Incidence

namespace Port

open Langlands

variable {p : ℕ} [Fact p.Prime] {K₀ K : GField} {ε δ L : ℝ} {m z : ℕ}
variable (P : Port p K₀ K ε δ L m)

abbrev placeOf := P.r.place P.v

def residue := (P.placeOf.below P.le).inertiaDeg ℚ

lemma residue_span : L = P.residue * P.placeOf.phaseData.L := by
  have : P.placeOf.below P.le = light p K₀ := by
    rw [placeOf, P.place]
    exact K.below_visible ..
  have hL : P.placeOf.phaseData.L = log p := by
    change log P.placeOf.p.val = _
    rw [placeOf, P.place, light, K.p_visible]
  rw [hL, residue, this]
  exact P.stretch_eq

structure Buoy (z : ℕ) (S : Finset K.G) : Prop where
  regular : ∃ j, P.placeOf.phaseData.Regular S P.residue j
  contact : P.placeOf.phaseData.ContactLE S (b p m z)
  card : (S.card : ℝ) / K.d = 1 / K₀.d * (1 / U p z ^ 4)

lemma Buoy.shift {P : Port p K₀ K ε δ L m} {S} (h : P.Buoy z S) (g : Gp p) :
    P.Buoy z (S.leftMul (sail K g)) :=
  ⟨h.regular.imp fun _ => FinPlace.regular_leftMul (P.decomp g),
    FinPlace.contactLE_leftMul (P.decomp g) h.contact,
    by rw [Finset.card_leftMul, h.card]⟩

theorem buoy [LocalContactSum] (hz : z ≤ m) (a : K₀.G) :
    ∃ S, P.Buoy z S ∧ ∀ x ∈ S, GField.res P.le x = a := by
  let v := P.placeOf
  have hb (S) : v.phaseData.ContactLE S (T m / 2) :=
    (v.contactLE S).mono (by
      dsimp only [v, placeOf]
      rw [P.place, light, K.p_visible]
      exact P.diff)
  obtain ⟨j,hj⟩ : thinBy p z ∣ v.relE P.le := by
    dsimp only [v, placeOf]; rw [P.place]
    exact (pow_dvd_pow _ (Nat.mul_le_mul_left 4 hz)).trans P.depth
  have hm : 0 < thinBy p z * j := by rw [← hj]; exact v.relE_pos P.le
  have hj0 : 0 < j := Nat.pos_of_mul_pos_left hm
  have hp := (v.below P.le).pickets_singleton a
  have hjle := Nat.le_of_dvd (v.relE_pos P.le) (show j ∣ _ by rw [hj]; exact dvd_mul_left ..)
  obtain ⟨S,hs,hc⟩ := v.exists_thinning P.le hp (hb _) hjle
  have hj' := Nat.cast_pos (α := ℝ) |>.mpr hj0
  refine ⟨S, ⟨⟨_, hs.regular (v.regular_lifts P.le hp) hj0⟩, hc.mono (le_of_eq ?_), ?_⟩, ?_⟩
  · rw [hj, Nat.cast_mul, thinBy_eq, b]
    field_simp
  · rw [v.card_thinning P.le hp hs, Finset.card_singleton, Nat.cast_one, hj,
      Nat.cast_mul, thinBy_eq]
    field_simp
  · exact fun _ hx => Finset.mem_singleton.mp (GField.mem_lifts.mp (hs.subset hx))

end Port
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
