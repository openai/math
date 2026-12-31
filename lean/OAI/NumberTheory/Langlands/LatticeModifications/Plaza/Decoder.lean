module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Decode
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Reads.Read
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Reverse

/-!
# Separate activation

Using uniform growth, we can use separate activations
for the two samples (high, low orders) in `Decode`.

Low normalized charge q (difference with baseline, divided
by order to the m) stays bounded. With x = t_low / t_high small,
the high-order normalized charge, rescaled, is
`α + x^m * (k * q - α)` for k our reading scale.
Thus very close to the sample value α when that varies
in a compact neighborhood of the desired reading.
The single-level clause is easier.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false


open Filter Set _root_.Topology

private lemma trust {A : Type} [TopologicalSpace A] {a : A × ℂ} {V : Set (A × ℂ)}
    (hV : V ∈ 𝓝 a) (k : ℂ) {m : ℕ} (pos : 0 < m) (C : ℝ) :
    ∃ W ∈ 𝓝 a, W ⊆ V ∧ ∃ δ > 0, ∀ h u q (x : ℝ),
      (h, u) ∈ W → ‖q‖ ≤ C → |x| < δ → (h, u + (x : ℂ)^m * (k * q - u)) ∈ V := by
  obtain ⟨openV, sub, ho, mem⟩ := mem_nhds_iff.mp hV
  let f (z : ((A × ℂ) × ℝ) × ℂ) :=
    (z.1.1.1, z.1.1.2 + (z.1.2 : ℂ)^m * (k * z.2 - z.1.1.2))
  have hf : Continuous f := by fun_prop
  have in_f : {(a, (0 : ℝ))} ×ˢ Metric.closedBall (0 : ℂ) C ⊆ f ⁻¹' openV := by
    rintro ⟨i, q⟩ ⟨rfl, -⟩
    simpa [f, zero_pow pos.ne'] using mem
  obtain ⟨P, K, op, -, base, ball, use⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall ..) (ho.preimage hf) in_f
  obtain ⟨U, hU, d, hd, slot⟩ := mem_nhds_prod_iff.mp
    (op.mem_nhds (base (mem_singleton (a, 0))))
  obtain ⟨δ, posδ, small⟩ := Metric.mem_nhds_iff.mp hd
  refine ⟨U ∩ V, inter_mem hU hV, inter_subset_right, δ, posδ, ?_⟩
  intro h u q x hu hq hx
  have : (((h, u), x), q) ∈ P ×ˢ K :=
    ⟨slot ⟨hu.1, small (by simpa [Metric.mem_ball] using hx)⟩,
      ball (by simpa [Metric.mem_closedBall] using hq)⟩
  exact sub (use this)

private noncomputable def due (b d root : ℂ) (m : ℕ) (t : ℚ) :=
  b + (t : ℂ)^m / m.factorial * d - root

private noncomputable def readingScale (factor : ℝ) (m : ℕ) :=
  ((-factor * m.factorial : ℝ) : ℂ)

private lemma alone {b d : ℂ} {f : ℝ} {m : ℕ} {t : ℚ} (ht : 0 < t) :
    readingScale f m * (due b d b m t / (t : ℂ)^m) = -(f : ℂ) * d := by
  have t_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have m_ne : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  unfold readingScale due
  rw [add_sub_cancel_left]
  push_cast
  field_simp

private lemma drift {b d root : ℂ} {f : ℝ} {m : ℕ} {s t : ℚ}
    (hs : 0 < s) (ht : 0 < t) :
    let w := -(f : ℂ) * d
    readingScale f m * (due b d root m t / (t : ℂ)^m) =
      w + (((s : ℝ) / t : ℝ) : ℂ)^m * (readingScale f m * (due b d root m s / (s : ℂ)^m) - w) := by
  have t_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have s_ne : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have m_ne : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  unfold readingScale due
  dsimp only
  push_cast
  rw [div_pow]
  field_simp
  ring

open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis

open DG
open scoped Ac

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [VelocityKit.{0}]
variable [Db.Law]


open Exchange.Glacier

namespace Station

variable {U : UFrame I} {H : Station W U}
variable {D : Daylight S} {r : Wall.Reservoir}
  {p : H.Pulse} {c : Seal.Mode} {e : H.spool} {y : H.Y c e} {ψ : y.hall.cat → ℂ}

omit [VelocityKit] in
private lemma invoice {b d : ℂ} {s : ℚ} (h : H.Heard p y ψ b d s) :
    Quote (H.P.seat.lights p.o I) U H.G H.a H.recd c y.O.root ψ s
      (due b d (H.baseline y ψ) H.m s) := by
  obtain ⟨Z, ⟨f, hf⟩, val⟩ := h
  refine ⟨Z, f, hf, ?_⟩
  rw [val]
  rfl

variable [HaveLocale]

theorem Decode.reads {Ω : Anchor.Plaque S} {L : Offset S.n k → ℂ}
    (h : H.Decode D r p y ψ Ω L)
    (bound : 0 < H.m ∧ ∃ C : ℝ, ∀ᶠ s : ℚ in atTop, ∀ q : H.Pulse, H.Clear D r false q →
      ∀ u, Quote (H.P.seat.lights q.o I) U H.G H.a H.recd c y.O.root ψ s u →
      ‖u / (s : ℂ)^H.m‖ ≤ C) :
    H.Reads D r p y ψ (-H.factor) (reverse H.P.l Ω) (fun g => L g⁻¹) := by
  obtain ⟨hm, C, bd⟩ := bound
  constructor
  · exact h.1.comp continuous_inv.continuousOn (by rw [closure_reverse]; exact fun _ hg => hg)
  rw [closure_reverse]
  intro g hg V hV ε hε
  obtain ⟨W', hW, sub, δ, hδ, steer⟩ := trust hV (readingScale H.factor H.m) hm C
  let f (p : Offset S.n k × ℂ) := (p.1⁻¹, p.2)
  have hf : f ⁻¹' W' ∈ 𝓝 (g⁻¹, L g⁻¹) :=
    (continuous_fst.inv.prodMk continuous_snd).continuousAt (by simpa only [inv_inv])
  obtain ⟨n, budget⟩ := eventually_atTop.mp bd
  obtain ⟨N, large⟩ := exists_rat_gt (max (max (1 / ε) (1 / δ)) n)
  obtain ⟨⟨le, ld⟩, ln⟩ := (max_lt_iff.trans (and_congr_left' max_lt_iff)).mp large
  have np : 0 < (N : ℝ) := lt_trans (by positivity) le
  obtain ⟨x, _, mem, q, clear, shift, b, d, rfl, t, ht, high, alt⟩ :=
    h.2 g⁻¹ hg _ hf N
  have tp : 0 < t := (Rat.cast_pos.mp np).trans ht
  let Dₜ := due b d (H.baseline y ψ) H.m t
  refine ⟨x⁻¹, q, clear, by rwa [inv_inv], Dₜ / (t : ℂ)^H.m, ?_, ?_⟩
  · refine ⟨t, tp, ?_, Dₜ, invoice high, .inl ?_⟩
    · exact (div_lt_iff₀' hε).mp (le.trans (Rat.cast_lt.mpr ht))
    · have : (t : ℂ) ≠ 0 := by exact_mod_cast tp.ne'
      field_simp
  · change (x⁻¹, readingScale H.factor H.m * _) ∈ V
    dsimp only [Dₜ]
    rcases alt with rfl | ⟨s, q', hs, -, gap, clear', low⟩
    · rw [alone tp]
      exact sub mem
    · have sp : 0 < s := (Rat.cast_pos.mp np).trans hs
      have lb : n ≤ s := ((Rat.cast_lt.mp ln).trans hs).le
      rw [drift sp tp]
      refine steer _ _ _ _ mem (budget s lb q' clear' _ (invoice low)) ?_
      rw [abs_of_pos (by positivity)]
      apply (div_lt_iff₀ (Rat.cast_pos.mpr tp)).mpr
      calc
        (s : ℝ) ≤ (δ * N) * s :=
          le_mul_of_one_le_left (by positivity) ((div_lt_iff₀' hδ).mp ld).le
        _ = _ := mul_assoc ..
        _ < δ * t := mul_lt_mul_of_pos_left (by exact_mod_cast gap) hδ

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
