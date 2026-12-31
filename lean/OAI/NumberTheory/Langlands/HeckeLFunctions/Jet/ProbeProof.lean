module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Probe
public import OAI.NumberTheory.Langlands.HeckeLFunctions.DetectsPair
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.JetCost
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Dual
import OAI.NumberTheory.Langlands.QuatStr.Rank
import OAI.Analysis.Langlands.Square.SquareDecomp

/-!
# Reduction to Probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open Analysis.Langlands

open FundamentalCurve Forms
open scoped ComplexConjugate InnerProductSpace

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {n d : ℕ}

attribute [local instance] InnerProductSpace.complexToReal

private lemma cross_eval (Q : QuatStr H) (p : PairIdx n) (u v : H) (z : Legs n H) :
    ⟪v, (wtT Q (2 • PSquare.sq ℝ z)).2 p u⟫_ℝ = cross Q u v (z p.i) (z p.j) := by
  rw [two_smul ℕ, map_add, Prod.snd_add, Pi.add_apply, PSquare.sq_def, wtT_mul_snd,
    add_apply, add_apply, Q.proj_rankOne_complex]
  have aux (w : H) : let t := (4 : ℝ)⁻¹ • w; (t + t) + (t + t) = w := by
    dsimp
    rw [← add_smul, ← add_smul]
    norm_num
  rw [aux]
  change (⟪v, _⟫_ℂ).re = _
  rw [inner_add_right, inner_smul_right, inner_smul_right, cross, Q.omega_apply, Q.omega_apply,
    inner_conj_symm, inner_conj_symm]

private lemma invoice_eval (Q : QuatStr H) (p : PairIdx n) (u v : H) (z : Bool → Fin d → Legs n H) :
    ⟪v, (wtT Q (invoice z)).2 p u⟫_ℝ =
      cash (fun σ r => cross Q u v (z σ r p.i) (z σ r p.j)) := by
  simp only [invoice, cash, map_sub, map_sum, Prod.snd_sub, Prod.snd_sum, Pi.sub_apply,
    Finset.sum_apply, sub_apply, sum_apply,
    inner_sub_right, inner_sum, cross_eval]

private lemma invoice_diag (Q : QuatStr H) (z : Bool → Fin d → Legs n H) (i : Fin n) :
    (wtT Q (invoice z)).1 i = 2 * cash (fun σ r => ‖z σ r i‖^2) := by
  simp only [invoice, cash, two_smul, map_sub, map_sum, map_add, Prod.fst_sub, Prod.fst_sum,
    Prod.fst_add, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    PSquare.sq_def, wtT_mul_fst, real_inner_self_eq_norm_sq, Finset.sum_add_distrib]
  ring

private lemma cash_reading (Q : QuatStr H) (z : Bool → Fin d → Legs n H)
    (p : PairIdx n) {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (c : Dial) (w : ℝ) :
    cash (fun σ r => reading c Q (w • u) (w • v) (z σ r p.i) (z σ r p.j)) =
      w^2 * gaze c.a c.b ((wtT Q (invoice z)).1 p.i) ((wtT Q (invoice z)).1 p.j)
        ⟪v, (wtT Q (invoice z)).2 p u⟫_ℝ := by
  have eq := invoice_eval Q p (w • u) (w • v) z
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at eq
  rw [invoice_diag, invoice_diag]
  simp only [reading, gaze, norm_smul, hu, hv, mul_one, Real.norm_eq_abs, sq_abs, cash,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul] at *
  linear_combination -(c.a : ℝ) * (c.b : ℝ) * eq

variable {Q : QuatStr H} {a : Trop.Price k R} {j : Legs n H →L[ℝ] a.q.H}
  [Points.HeightAPI k]

private lemma pays_gaze (h : Probes Q a j) (z : Bool → Fin d → Legs n H)
    (p : PairIdx n) {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (c : Dial) (t : ℝ) (ht : 0 < t) (ht' : t < 2) :
    Pays a (PSquare.map j (invoice z))
      (t * gaze c.a c.b ((wtT Q (invoice z)).1 p.i) ((wtT Q (invoice z)).1 p.j)
        ⟪v, (wtT Q (invoice z)).2 p u⟫_ℝ) := by
  let m (i : Fin n) := ∑ s, ∑ r, ‖z s r i‖^2
  obtain ⟨C,hC⟩ := (Set.finite_range m).bddAbove
  obtain ⟨B, hB⟩ := exists_nat_gt (max (C/(2-t)) 1)
  obtain ⟨hcB, h1B⟩ := max_lt_iff.mp hB
  have hp : 0 < B := by exact_mod_cast (zero_lt_one.trans h1B)
  have hsq : (B : ℝ) ≤ (B : ℝ)^2 := le_self_pow₀ h1B.le (by decide)
  let w := B * √t
  have ww : w^2 = B^2 * t := by rw [mul_pow, Real.sq_sqrt ht.le]
  have ok (x : H) (hx : ‖x‖ = 1) (i : Fin n) : Enough B (fun s r => z s r i) (w • x) := by
    have hm := (hC (Set.mem_range_self i)).trans_lt
      ((div_lt_iff₀ (sub_pos.mpr ht')).mp (hcB.trans_le hsq))
    rw [Enough, norm_smul, hx, mul_one, Real.norm_eq_abs, sq_abs, ww]
    linear_combination hm
  rw [map_invoice]
  apply pays_invoice
  intro δ hd
  obtain ⟨e, x, hxe, hle⟩ := h.mixed p z B hp c _ _ (ok u hu _) (ok v hv _) δ hd
  rw [cash_reading _ _ _ hu hv, ww, mul_assoc] at hle
  refine ⟨e, x, hxe, fun D hD => ?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (zero_lt_one.trans h1B))
  rw [mul_sub]
  exact sub_le_iff_le_add.mpr ((hle D hD).trans
    (add_le_add le_rfl (le_mul_of_one_le_left hd.le (h1B.le.trans hsq))))

private lemma pays_spin (h : Probes Q a j) (z : Bool → Fin d → Legs n H)
    (p : PairIdx n) :
    Pays a (PSquare.map j (invoice z)) ((wtT Q (invoice z)).spin p) := by
  intro x D hx
  have hn := add_nonneg (a.nonneg (abs_nonneg D))
    (norm_nonneg (PSquare.map j (invoice z) - realize a x))
  rcases subsingleton_or_nontrivial H with s | s
  · refine le_trans ?_ hn
    have zi σ r : z σ r = 0 := by ext i; exact Subsingleton.elim ..
    simp [invoice, cash, zi, Weight.spin, spread2]
  · exact spread2_le _ hn fun u v hu hv c t ht ht' => pays_gaze h z p hu hv c t ht ht' hx

private lemma pays_single (h : Probes Q a j) (t : Tens n H) (i : Fin n) :
    Pays a (PSquare.map j t) |(wtT Q t).1 i| := by
  obtain ⟨e, he⟩ := h.single i
  have hm :
      PSquare.lift (innerSL ℝ) ∘L PSquare.map e.f ∘L PSquare.map j =
      PSquare.lift (innerSL ℝ) ∘L Tens.proj i := by
    refine PSquare.ext_sq (fun z => ?_)
    simp only [ContinuousLinearMap.comp_apply, Tens.proj, PSquare.map_sq, PSquare.lift_sq]
    change ⟪e.f (j z), e.f (j z)⟫_ℝ = ⟪z i, z i⟫_ℝ
    simp only [real_inner_self_eq_norm_sq, he]
  apply e.pays
  rw [wtT_fst, ← ContinuousLinearMap.comp_apply _ (Tens.proj i), ← hm]
  apply pays_trace e.good

private lemma as_invoice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Square ℝ E) :
    ∃ d, ∃ z : Bool → Fin d → E, Square.mapP LinearMap.id t = invoice z := by
  classical
  obtain ⟨d, r, v, hr, rfl, -⟩ := Square.exists_twice (0 : E →ₗ[ℝ] ℝ) t
    (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨d, (fun
    | false, i => if r i = 2 then v i else 0
    | true, i => if r i = 2 then 0 else v i), ?_⟩
  rw [invoice, cash, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Square.mapP_sq]
  rcases hr i with h|h <;>
    norm_num [h, two_smul]

/-- The probe criterion yields detection. -/
theorem Probes.detectsPair (h : Probes Q a j) : DetectsPair Q a j := by
  intro x D hx t p
  induction t using (Square.denseRange_mapP ℝ (Legs n H)).induction_on with
  | hp =>
    unfold Weight.spin spread2
    exact isClosed_le (by fun_prop)
      (continuous_const.add (((PSquare.map j).continuous.sub continuous_const).norm))
  | ih t =>
    obtain ⟨d,z,e⟩ := as_invoice t
    rw [e]
    exact pays_spin h z p hx

theorem Probes.detects (h : Probes Q a j) : Detects Q a j := by
  intro x D hx t
  have hn := add_nonneg (a.nonneg (abs_nonneg D))
    (norm_nonneg (PSquare.map j t - realize a x))
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hn).mpr ?_)
    ((pi_norm_le_iff_of_nonneg hn).mpr ?_)
  · exact fun i => pays_single h t i hx
  · intro p
    refine le_trans ?_ (h.detectsPair hx t p)
    refine le_trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 4)) ?_
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
