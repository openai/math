module

public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel.Recovery
import OAI.NumberTheory.Langlands.PlacesLocal
import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure

/-!
# Single-coefficient criterion

Paper 7, rec:hankel. The local recurrence polynomial is globally
integral with root bound R at all archimedean places iff the log of
the single count is o(n). Parameter condition relaxed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel

open ArithmeticGeometry.Langlands

open Polynomial _root_.NumberField Module Filter Topology

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {c : Codec E K} {R : ℝ}
  {P : (integers K)[X]} {p : Schedule c R}

private lemma root_bound {L : Type} [NormedField L] {F : L[X]}
    (hf : F.Monic) {R : ℝ} (hr : 0 < R)
    {A G : ℕ → ℝ} {a : ℝ} (ha : Rate A a) (hg : Rate G (a + Real.log R))
    (step : ∀ᶠ j in atTop, ∀ i, i ≤ F.natDegree → A j * ‖top F (j+i)‖ ≤ G j)
    {x} (hx : F.IsRoot x) :
    ‖x‖ ≤ R := by
  by_contra! lt
  obtain ⟨b, hb⟩ := root_run hf hx
  let C := ∑ i, ‖b i‖
  have h : a + Real.log ‖x‖ ≤ a + Real.log R := by
    refine (ha.mul (Rate.geo (hr.trans lt))).le (hg.const_mul
      (show 0 < C + 1 from add_pos_of_nonneg_of_pos (Finset.sum_nonneg
        (fun _ _ => norm_nonneg _)) one_pos)) ?_
    filter_upwards [step, ha.pos, hg.pos] with j h pos pos'
    rw [← norm_pow, ← hb, run]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) pos.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) pos'.le)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ i.isLt)) (norm_nonneg _)
  exact (Real.log_lt_log hr lt).not_ge (by linarith)

variable {r : Digits c} {Q : E[X]}

local notation "ι" => algebraMap (integers K) K

variable (P p r Q) in
private structure Recovered : Prop where
  monic : Q.Monic
  degree : Q.natDegree = P.natDegree
  agree : ∀ᶠ j in atTop, ∀ u a, Spot P p r j u a → (a : E) = u * top Q j
  samples : ∃ T, Rate T 0 ∧ ∀ᶠ j in atTop,
    (∃ u, Window P p r j u ∧ (u : ℝ) ≤ T j) ∧
    (∃ u, Window P p r j u ∧ B p j ≤ 2 * T j * u)

private lemma arch (h : Recovered P p r Q) (σ : E →+* ℂ)
    {x} (hx : (Q.map σ).IsRoot x) :
    ‖x‖ ≤ R := by
  obtain ⟨T, ht, hw⟩ := h.samples
  have rate := (ht.const_mul two_pos).mul ((D_rate p r).add Q.natDegree)
  rw [zero_add, dRate, add_comm] at rate
  refine root_bound (h.monic.map σ) p.posR (B_rate p) rate ?_ hx
  filter_upwards [eventually_forall_ge_atTop.mpr h.agree, hw, ht.pos] with j eq w pos i l
  rw [h.monic.natDegree_map] at l
  obtain ⟨u, win, high⟩ := w.2
  obtain ⟨a, ha⟩ := win i (by rw [← h.degree]; omega)
  refine (mul_le_mul_of_nonneg_right high (norm_nonneg _)).trans ?_
  rw [mul_assoc, top_map h.monic]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e := (norm_embedding_le_house _ σ).trans ha.low
  rw [eq _ (by omega) _ _ ha, map_mul, map_natCast, norm_mul, Complex.norm_natCast] at e
  exact e.trans (D_mono _ _ (by omega))

private lemma nonarch {L : Type} [NormedField L] (h : Recovered P p r Q)
    (σ : E →+* L)
    (low : ∀ u : ℕ, (u : ℝ)⁻¹ ≤ ‖(u : L)‖)
    (int : ∀ a : 𝓞 E, ‖σ a‖ ≤ 1)
    {x} (hx : (Q.map σ).IsRoot x) :
    ‖x‖ ≤ 1 := by
  obtain ⟨T, ht, hw⟩ := h.samples
  have rate : Rate T (0 + Real.log 1) := by simpa using ht
  refine root_bound (h.monic.map σ) one_pos (Rate.const one_pos) rate ?_ hx
  filter_upwards [eventually_forall_ge_atTop.mpr h.agree, hw] with j eq w i l
  rw [h.monic.natDegree_map] at l
  obtain ⟨u, win, small⟩ := w.1
  obtain ⟨a, ha⟩ := win i (by rw [← h.degree]; omega)
  rw [one_mul, top_map h.monic]
  refine le_trans ?_ small
  rw [← mul_one (u : ℝ), ← inv_mul_le_iff₀ (by exact_mod_cast ha.pos)]
  have e := int a
  rw [eq _ (by omega) _ _ ha, map_mul, map_natCast, norm_mul] at e
  exact (mul_le_mul_of_nonneg_right (low _) (norm_nonneg _)).trans e

private lemma nonarch_coeff {L : Type} [NormedField L] [IsUltrametricDist L]
    [IsAlgClosed L] {F : L[X]} (hf : F.Monic)
    (bd : ∀ x, F.IsRoot x → ‖x‖ ≤ 1) (i) :
    ‖F.coeff i‖ ≤ 1 := by
  have mem : F ∈ lifts (algebraMap (integers L) L) := by
    rw [(IsAlgClosed.splits F).eq_prod_roots_of_monic hf]
    refine Subsemiring.multiset_prod_mem _ _ fun g hg => ?_
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hg
    let a : integers L := ⟨x, bd x (mem_roots'.mp hx).2⟩
    rw [mem_lifts]
    refine ⟨X - C a, ?_⟩
    rw [Polynomial.map_sub, map_X, map_C]
    rfl
  obtain ⟨a, e⟩ := (lifts_iff_coeff_lifts _).mp mem i
  rw [← e]
  exact a.property

private lemma integral (h : Recovered P p r Q) :
    Q ∈ lifts (algebraMap (𝓞 E) E) := by
  rw [lifts_iff_coeff_lifts]
  intro i
  suffices g : ∀ v : FinPlace E, v.toPlace.abv (Q.coeff i) ≤ 1 from
    IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one E _
      (fun v => (FinPlace.abv_le_one_iff v _).mp (g v))
  intro v
  let σ := (algebraMap v.Comp (AlgClosure v.Comp)).comp (algebraMap E v.Comp)
  have e (x) : ‖σ x‖ = v.toPlace.abv x := by
    rw [RingHom.comp_apply, norm_algebraMap', Place.norm_algebraMap]
  rw [← e, ← coeff_map]
  refine nonarch_coeff (h.monic.map σ) (fun x => nonarch h σ ?_ ?_) i
  · intro u
    rw [← map_natCast (algebraMap v.Comp (AlgClosure v.Comp)), norm_algebraMap']
    exact nat_lower _ _
  · intro a
    rw [e]
    exact v.abv_int_le_one a

variable (r)

/-- rec:hankel with a relaxed parameter condition. -/
theorem single_test (h : Setting P p) :
    Tendsto (fun n => Real.log (p.single r P n) / n) atTop (𝓝 0) ↔
      ∃ G : (𝓞 E)[X], G.Monic ∧ G.map c.int = P ∧ InDisk G R := by
  constructor
  · intro t
    have slow : Rate (fun j => p.single r P j) 0 :=
      ⟨.of_forall fun j => by exact_mod_cast p.single_pos r P j, t⟩
    obtain ⟨Q, monic, e, agree⟩ := recovery h slow
    have deg : Q.natDegree = P.natDegree := by
      rw [← monic.natDegree_map c.emb, e, h.monic.natDegree_map]
    have recd : Recovered P p r Q := ⟨monic, deg, agree, samples P p r h.slow slow⟩
    obtain ⟨G, rfl⟩ := (mem_lifts _).mp (integral recd)
    have inj : Function.Injective (algebraMap (𝓞 E) E) := fun _ _ he => Subtype.ext he
    refine ⟨G, ?_, ?_, ?_⟩
    · apply inj
      rw [← leadingCoeff_map_of_injective inj, monic.leadingCoeff, map_one]
    · apply Polynomial.map_injective ι (fun _ _ he => Subtype.ext he)
      rw [← e, Polynomial.map_map, Polynomial.map_map]
      rfl
    · intro σ x hx
      apply arch recd σ
      rwa [Polynomial.map_map]
  · rintro ⟨G, monic, rfl, disk⟩
    have deg : 0 < G.natDegree := by rw [← monic.natDegree_map c.int]; exact h.deg
    exact upper_log (sharp p r monic deg disk).2 (p.single_pos r _)

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel
