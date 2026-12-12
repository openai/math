module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FieldIsomorphism
public import OAI.NumberTheory.Transcendence.PadicSchanuel.PolynomialContact.Statement
public import OAI.NumberTheory.Transcendence.PadicSchanuel.IntegralScale
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ApproximationData
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.ConcentrationSpec
public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Separation
import OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer.RootCoordinates

/-!
# Concentration of Kummer shifts

Short multiplicative relations yield the additive relations required for
polynomial contact. The split product-formula law gives mass to the embeddings
that realize each requested Kummer shift.

The approximation scale and its separation bounds are chosen for the unpowered
tuple. These bounds leave room to choose the exponent that shrinks the additive
coordinates for the later arc construction.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer

open Filter

@[expose] public def Packets : Prop :=
  ∀ {p n : ℕ} [Fact p.Prime] (z : Fin n → ℂ_[p]),
    (∀ j : ℕ, Counterexample p n (fun i => (p : ℂ_[p]) ^ j * z i)) →
    ∀ ε : ℝ, 0 < ε → ∃ s : IntegralScale, s.a < ε ∧
      ∃ e : ProductFormula.PadicAlgEquiv p,
        ∀ (j L : ℕ), L.Prime → L ≠ p →
        ∀ tc, IsAlgebraic ℚ tc →
        ∀ good, ProductFormula.Adjustable good →
          ∃ P : Packet s.clock (fun i => (p : ℂ_[p]) ^ j * z i) (e tc) tc L,
            (∀ i, good (P.μ i)) ∧ Nonempty (BoundedJacobianSystem s.clock P.h P.b)

private theorem eventually_choose {I A : Type} {l : Filter I} [l.NeBot]
    {good : A → Prop} {R : I → A → Prop} (h : ∀ᶠ i in l, ∃ a, good a ∧ R i a) :
    ∃ a : I → A, (∀ i, good (a i)) ∧ ∀ᶠ i in l, R i (a i) := by
  obtain ⟨_, a, ha, _⟩ := h.exists
  choose f hf hf' using show ∀ i, ∃ a, good a ∧ ((∃ b, good b ∧ R i b) → R i a) by
    intro i
    by_cases h : ∃ b, good b ∧ R i b
    · obtain ⟨b, hb, hb'⟩ := h
      exact ⟨b, hb, fun _ => hb'⟩
    · exact ⟨a, ha, fun h' => (h h').elim⟩
  exact ⟨f, hf, h.mono hf'⟩

namespace RootShiftData

variable {p n : ℕ} [Fact p.Prime] {z : Fin n → ℂ_[p]} {s : Source z}
variable {e : ProductFormula.PadicAlgEquiv p} {tc : ℂ} {L : ℕ} (d : RootShiftData s e tc L)

lemma level_bound : ∀ᶠ i in s.c.U,
    ((L ^ d.m i : ℕ) : ℝ) ≤ s.c.k i ^
      (s.family.ξ / (4 * (Fintype.card (Coord n) + Fintype.card d.J + 2 : ℝ))) := by
  have hexp : s.c.a <
      s.family.ξ / (4 * (Fintype.card (Coord n) + Fintype.card d.J + 2 : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ s.a_pos.le) s.margin
    have h : (d.J.card : ℝ) ≤ n := by exact_mod_cast d.J.card_le_univ.trans (Fintype.card_fin n).le
    simp only [Coord, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Nat.cast_add]
    linarith
  filter_upwards [((s.c.kpow_rate _).const_mul L).le hexp] with i hi
  rw [Nat.cast_pow]
  exact (d.m_le i).trans hi

lemma save_factor : 1000 * s.c.a ≤ s.family.ξ / 2 := by
  change 1000 * s.a ≤ _
  linarith [s.margin, s.a_pos, mul_nonneg s.a_pos.le (Nat.cast_nonneg (α := ℝ) n)]

private def budget (s : Source z) (i : ℕ) : ℝ :=
  1 + (s.m + 1 + (s.family.R + 1)) * s.family.H i

lemma receipts [ProductFormula.PacketConcentration] (hL : L.Prime) (hLp : L ≠ p) (ht : IsAlgebraic ℚ tc)
    {good : ProductFormula.Law p → Prop} (hg : ProductFormula.Adjustable good) :
    ∃ μ, (∀ i, good (μ i)) ∧ d.Receipt μ := by
  have choose_law : ∀ᶠ i in s.c.U, ∃ ν, good ν ∧ (∀ l, ν.h (s.base e i l) ≤ budget s i) ∧
      ∀ α, s.c.k i ^ (1000 * s.c.a - 1) ≤ ν.mass (d.zone i α) := by
    have service := ProductFormula.PacketConcentration.has hg (fun j => (s.hz.norm_point j).le) s.family e ht d.J
    filter_upwards [service.filter_mono s.u_le, d.level_bound, d.shift] with i hs hlevel hshift
    have hcop := (Nat.coprime_primes hL Fact.out).mpr hLp
    have hζ : e (d.ζ i) ^ (L ^ d.m i) = 1 := by
      rw [← map_pow, (d.ζ_prim i).pow_eq_one, map_one]
    obtain ⟨ν, hν, htν, hit⟩ := hs (fun l => .inl l) _ (hcop.pow_left _) hlevel
      _ (d.r_pow i) (d.r_near i) _ hζ
    refine ⟨ν, hν, htν, fun α => ?_⟩
    obtain ⟨g, hw, ht', hfix, hr⟩ := hshift α
    specialize hit (fun l => d.u i * α l) ⟨g, ht', hw, by rwa [hfix]⟩
    refine (s.c.kpow_mono i (sub_le_sub save_factor le_rfl)).trans (hit.trans (ν.mass_mono ?_))
    rintro σ ⟨htσ, hb, hrσ⟩
    rw [e.symm_apply_apply] at hrσ
    refine ⟨htσ, fun l => (hb l).trans ?_, hrσ⟩
    rw [Real.exp_le_exp, neg_le_neg_iff]
    refine (Real.rpow_one _).ge.trans (s.c.kpow_mono i ?_)
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) s.family.hξ.1.le)
  obtain ⟨μ, hg', hμ⟩ := eventually_choose choose_law
  refine ⟨μ, hg', ?_, hμ.mono fun _ h => h.2⟩
  intro l
  have hsub : s.c.Sub (budget s) := (s.c.sub_const _).add (s.size.const_mul _)
  exact hsub.of_le (hμ.mono fun i h => ⟨(μ i).toLaw.h_nonneg _, h.1 l⟩)

lemma stamp (contact : PolynomialContact) (j : ℕ) :
    Nonempty (BoundedJacobianSystem s.c d.J.card (s.center e j)) := by
  obtain ⟨l, hl⟩ := s.center_varies e j
  have h := d.rows j
  -- Choose the individual rows where the row guarantee holds.
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ↥(d.Jᶜ) → Fin n → ℤ, ∀ᶠ i in s.c.U, ∀ q,
      (∀ k, ‖r i q k‖ ≤ d.B i) ∧ r i q q ≠ 0 ∧
      (∀ k ∉ d.J, k ≠ q.val → r i q k = 0) ∧
      ∏ k, s.center e j i (.inl k) ^ r i q k = 1 ∧
      ∑ k, (r i q k : ℂ) * (s.center e j i (.inr k) - 1) = 0 := by
    obtain ⟨t, ht, hrows⟩ := h.exists_mem
    choose! f hf using fun i (hi : i ∈ t) (q : ↥(d.Jᶜ)) =>
      hrows i hi _ (Finset.mem_compl.mp q.property)
    exact ⟨f, mem_of_superset ht (fun i hi => hf i hi)⟩
  apply contact _ _ (s.hard j) _ (.of_forall (s.center_ne e j)) (s.center_locus e j)
    ⟨l, .of_forall hl⟩ _ r
  exact {
    small q k := d.small.of_bound (hr.mono fun _ h => (h q).1 k)
    pivot := hr.mono fun _ h q => (h q).2.1
    diagonal := hr.mono fun _ h q k ne => (h q).2.2.1 k
      (Finset.mem_compl.mp k.property) (Subtype.val_injective.ne ne.symm)
    y := hr.mono fun _ h q => (h q).2.2.2.1
    z := hr.mono fun _ h q => (h q).2.2.2.2
  }

end RootShiftData

public theorem Packets.of_contact_and_concentration [Approximation.HasApproximationFamilies]
    [ProductFormula.PacketConcentration]
    (sep : OAI.NumberTheory.Transcendence.Schanuel.Orbit.Separation) (contact : PolynomialContact) (worlds : ComplexPadicIsomorphism) : Packets := by
  intro p n hp z hard ε hε
  obtain ⟨s, hs⟩ := exists_source hard ε hε
  obtain ⟨e⟩ := worlds p
  refine ⟨s.drum, hs, e, ?_⟩
  intro j L hL hLp tc ht good hg
  obtain ⟨d⟩ := exists_rootShiftData s e sep ht hL hLp
  obtain ⟨μ, hμ, hr⟩ := d.receipts hL hLp ht hg
  obtain ⟨P, hcard, hb, hP⟩ := hr.packet j
  refine ⟨P, ?_, ?_⟩
  · rw [hP]
    exact hμ
  · rw [hcard, hb]
    exact d.stamp contact j

end OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer
