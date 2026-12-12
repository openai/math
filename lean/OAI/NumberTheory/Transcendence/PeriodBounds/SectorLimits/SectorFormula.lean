module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.SectorCut

/-!
# Sector formulas

*Arithmetic estimates* B7 mixed resolution in the sectors: compare with
recording the histogram on every leg at every *position*.
That partition refines ours, even with multiple original legs
at a single position, since any local observable (per-leg score,
histogram indicator) gives an additive score on the positioned format.
Then use two masks. Adapts code from OAI.NumberTheory.Transcendence.PeriodRelations.Score (esp. Thermal;
see there for further credits).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

variable {S X : Type} {n : ℕ} {L : Layout S X} (u : CoordinateExponents L) (fine : Set S)
  (pos : S → Plane) (T : X → ℂ)

private lemma swatch_at (i : S) : L.At i (swatch u i) :=
  (L.at_coord i).then_apply _

private lemma rule_eq (i : S) (w y z : Fin n → X) (h : (L.pow n).rel i y z) :
    sectorRule u fine i w y ↔ sectorRule u fine i w z := by
  have t : total (swatch u i) n y = total (swatch u i) n z :=
    Finset.sum_congr rfl fun j _ => swatch_at u i _ _ (h j)
  have c : ∀ j, L.coord i (y j) = L.coord i (z j) :=
    fun j => L.at_coord i _ _ (h j)
  have k : counts L i y = counts L i z := by funext j; simp [counts, c]
  rw [sectorRule,sectorRule,t,k]

variable [Fintype S]

private theorem add : IsScore L (stain u) :=
  (IsScore.sum fun i => .of_at (swatch_at u i)).congr fun _ => by simp [stain]

private lemma sum_total (w : Fin n → X) :
    total (stain u) n w = ∑ i, total (swatch u i) n w := by
  simp only [total, stain, Finset.sum_apply]
  rw [Finset.sum_comm]

private lemma foil_total {w z : Fin n → X} (h : foil u fine w z ≠ 0) :
    total (stain u) n w = total (stain u) n z := by
  have hh : ∀ i, sectorRule u fine i w z :=
    by_contra fun hn => h (ite_eq_right hn)
  rw [sum_total, sum_total]
  exact Finset.sum_congr rfl fun i _ => (hh i).1

private lemma foil_pure (w : Fin n → X) :
    ((L.map pos).pow n).Pure (foil u fine w) := by
  suffices h : (L.pow n).Pure (foil u fine w) by
    simpa only [Layout.pow, Layout.map_pi] using h.map pos
  let g (i : S) (z) : ℂ := if sectorRule u fine i w z then 1 else 0
  have hg (i : S) : (L.pow n).At i (g i) :=
    fun y z h => by simp [g, rule_eq u fine i w y z h]
  refine (Layout.pure_prod (s := Finset.univ) fun i _ => (hg i).pure).congr fun z => ?_
  unfold foil
  split
  · rename_i h
    simp [g, h]
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

variable [Fintype X]

omit [Fintype S] in
private lemma refine_rule {w z : Fin n → X} (h : sect (L.map pos) w = sect (L.map pos) z) (i) :
    sectorRule u fine i w z := by
  refine ⟨((IsScore.of_at (swatch_at u i)).map pos).total_eq h, fun _ => ?_⟩
  funext j
  exact ((IsScore.of_at
    ((L.at_coord i).then_apply (fun k => if k = j then 1 else 0))).map pos).total_eq h

variable [Nonempty X]

omit [Fintype S] in
private lemma refine_piece (q : Sector (L.map pos) n) :
    piece q T = mask ℂ q * panel u fine T (sample q) := by
  funext z
  by_cases h : sect (L.map pos) z = q
  · have hw : sect (L.map pos) (sample q) = sect (L.map pos) z :=
      (Function.invFun_eq ⟨z,h⟩).trans h.symm
    simp [piece, panel, mask, h, foil, refine_rule u fine pos hw]
  · simp [piece, mask, h]

omit [Fintype S] in
private lemma refine_ne (q : Sector (L.map pos) n) (hq : piece q T ≠ 0) :
    panel u fine T (sample q) ≠ 0 :=
  fun h => hq (by rw [refine_piece u fine, h, mul_zero])

omit [Fintype X] [Nonempty X] in
private lemma weigh_panel (t) (w : Fin n → X) :
    panel u fine (weigh t T (stain u)) w =
      (Real.exp (total (stain u) n w / t) : ℂ) • panel u fine T w := by
  rw [panel, tpow_weigh, panel]
  funext z
  simp only [Pi.mul_apply, Pi.smul_apply, weigh_apply, smul_eq_mul]
  by_cases hz : foil u fine w z = 0
  · rw [hz, zero_mul, zero_mul, mul_zero]
  · rw [foil_total u fine hz, mul_left_comm]

private lemma thermal_test {t} (P : Thermal t) (hne : T ≠ 0)
    (w : Fin n → X) (hw : panel u fine T w ≠ 0) :
    P.log ((L.map pos).pow n) (panel u fine T w) + total (stain u) n w ≤
      n * P.log (L.map pos) (weigh t T (stain u)) := by
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_nat_mul, P.exp_log _ hw,
    P.exp_log _ (weigh_eq_zero.not.mpr hne), ← P.pow]
  set A := L.map pos
  calc
    _ = P.ρ (A.pow n) (panel u fine (weigh t T (stain u)) w) := by
      rw [weigh_panel, P.smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), ← Real.exp_mul,
        div_mul_cancel₀ _ P.tpos.ne', mul_comm]
    _ ≤ _ := P.mask (foil_pure u fine pos w)
      (fun _ => by unfold foil; split <;> simp) _

private lemma cold_test (v : Profile) (hne : T ≠ 0)
    (w : Fin n → X) (hw : panel u fine T w ≠ 0) :
    Real.log (v.ρ ((L.map pos).pow n) (panel u fine T w)) + total (stain u) n w ≤
      n * fee v (L.map pos) T (stain u) := by
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (zero_lt_one.trans_le (v.one_le _ hw)), exp_fee _ _ _ hne, ← rate_pow,
    panel, mul_comm (foil u fine w)]
  exact mask_le_rate v _ _ _ (foil_pure u fine pos w) fun _ hz => (foil_total u fine hz).le

public theorem facets : Facets where
  additive _ u := add u
  thermal L u fine pos T hne t P _ := by
    refine ⟨fun h n _ w hw => (thermal_test u fine pos T P hne w hw).trans
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)), fun h => ?_⟩
    rw [thermal_log_le_iff P ((add u).map pos) hne]
    intro n hn q hq
    refine le_trans ?_ (h n hn (sample q) (refine_ne u fine pos T q hq))
    apply add_le_add_left
    apply Real.log_le_log (P.pos _ hq)
    rw [refine_piece u fine]
    exact P.mask (mask_pure _ _) (fun _ => by unfold mask; split <;> simp) _
  cold L u fine pos T hne v _ := by
    refine ⟨fun h n _ w hw => (cold_test u fine pos T v hne w hw).trans
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)), fun h => ?_⟩
    rw [fee_le_iff_sector ((add u).map pos) hne]
    intro n hn q hq
    refine le_trans ?_ (h n hn (sample q) (refine_ne u fine pos T q hq))
    apply add_le_add_left
    apply Real.log_le_log (zero_lt_one.trans_le (v.one_le _ hq))
    rw [refine_piece u fine, mul_comm]
    simpa [rate_const] using
      mask_le_rate v _ (panel u fine T (sample q)) (fun _ => 0)
        (mask_pure ℂ q) (c := 0) fun _ _ => le_rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
