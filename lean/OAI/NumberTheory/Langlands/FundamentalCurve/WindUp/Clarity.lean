module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Axis
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Harmony
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Receipt
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Fidelity
import OAI.NumberTheory.Langlands.RenewalNarrow

/-! # Audibility determines the form -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace

open Width Filter Topology

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {R : Arith} [R.Full] {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R} {close : Bool}
variable {d : Type} [Fintype d]
variable {v : (d → ℂ) →ₗ[ℂ] m.height s close} {w : ℝ} {D : Set (Width d)}
variable {T T' : Diagram d R.B}

omit [Division] [R.Full] in
private theorem tests [SetupPricesAPI] (h : l.RunSetup m) (hw : 0 < w) :
    ∃ g : ℕ → Profile G, Profile.Narrow g 1 ∧
      Tendsto (fun n => (g n).moment / (g n).mass) atTop (𝓝 1) ∧
      ∀ n, Test l (g n) w ∧ (g n).moment ≠ 0 := by
  obtain ⟨f,hf⟩ := h.exists_tip 1
  have r : Tendsto (fun n => (f n).moment / (f n).mass) atTop (𝓝 1) := by
    simpa using hf.moment_div
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hf.mass.eventually (gt_mem_nhds hw)).and (r.eventually (lt_mem_nhds zero_lt_one)))
  have k := tendsto_add_atTop_nat N
  refine ⟨fun n => f (n+N),
    ⟨fun _ => hf.pos _, fun _ hu => k.eventually (hf.support _ hu)⟩, r.comp k, ?_⟩
  intro n
  obtain ⟨a,b⟩ := hN (n+N) (by omega)
  exact ⟨⟨hf.ok _,hf.regular _,hf.pos _,a⟩,
    ((div_pos_iff_of_pos_right (hf.pos _)).mp b).ne'⟩

variable [PencilExtension.{0}]

lemma Vibrates.axis {f S} (k : Vibrates l m s v w D T' f S)
    (hd : IsDomain D) (z : 0 ∈ D) (i : d) :
    let e := Pi.basisFun ℂ d i
    (vgram (completed D) T' e e).re = ‖v e‖^2 := by
  have u := axis_mem hd z i
  dsimp only
  rw [vgram, dxy, zero_add, ← mat_axis, k.isRank.eval (subset_completed u),
    ← mat_zero, k.isRank.eval (subset_completed z),
    k.rank _ u, k.rank _ z, (isScore_score v).zero, add_zero,
    Complex.ofReal_add, add_sub_cancel_left, Complex.ofReal_re, score_axis]

variable [Division.Laws] [DeviationAPI] [SkewAPI]

private lemma audible_clear (hd : IsDomain D) (z : 0 ∈ D)
    {g : ℕ → Profile G} {A : ℕ → Diagram d R.B} (narrow : Profile.Narrow g 1)
    (ratio : Tendsto (fun n => (g n).moment / (g n).mass) atTop (𝓝 1))
    (k : ∀ n, Vibrates l m s v w D T' (g n) (A n))
    (pos : (g 0).moment ≠ 0) :
    Clear m s v w (completed D) T' := by
  have glimit (x y) : Tendsto (fun n => gram (A n) x y) atTop
      (𝓝 (vgram (completed D) T' x y)) := by
    simp_rw [fun n => (k n).gram_echo x y, fun n => (k n).mass]
    simpa using ratio.ofReal.mul_const (vgram (completed D) T' x y)
  have hs := (k 0).valid
  have a : Tracks s ((m.height s close).subtype.comp v) A := by
    refine ⟨fun n => (k n).slot, ?_, ?_⟩
    · intro x
      have h : Tendsto
          (fun n => (((g n).mass : ℂ))⁻¹ • (g n).mean (m.heightRep s close) (v x))
          atTop (𝓝 (v x)) := narrow.mean (m.heightRep s close) (v x)
      apply ((continuous_subtype_val.tendsto (v x)).comp h).congr
      intro n
      change _ • (show m.height s close from _).val = _
      rw [← (k n).vec, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (narrow.pos n).ne')]
    · intro i
      have g := (Complex.continuous_re.tendsto _).comp (glimit (Pi.basisFun ℂ d i) (Pi.basisFun ℂ d i))
      rw [(k 0).axis hd z i] at g
      exact g
  have vert := (k 0).vertical pos
  have gram' (x y) : vgram (completed D) T' x y = ⟪v y,v x⟫_ℂ :=
    tendsto_nhds_unique (glimit x y) (a.gram_limit hs x y)
  refine ⟨vert, ?_, gram', ?_⟩
  · intro W hw
    rw [rank_of_gram v hs vert gram' hw, (k 0).rank _ z, (isScore_score v).zero, add_zero]
  · intro x y
    apply tendsto_nhds_unique _ (a.omega_limit hs x y)
    simp_rw [fun n => (k n).omega_echo x y, fun n => (k n).mass]
    simpa using ratio.ofReal.mul_const (s.vomega (completed D) T' x y)

theorem Audible.boosts [SetupPricesAPI] [RatesAPI] [EvalSlopeAPI]
    (b : Audible l m s v w D T) (h : l.RunSetup m) (hs : s.Valid) :
    (∃ T', Boosts s D T T') ∧
      ∀ T', Boosts s D T T' → Clear m s v w (completed D) T' := by
  refine ⟨PencilExtension.lift hs.effective b.pencil, ?_⟩
  intro T' ext
  obtain ⟨g,nar,rate,k⟩ := tests h (w := w)
    (by simpa [(isScore_score v).zero] using b.pos b.zero)
  choose S vib using (fun n => b.vibration h hs ext (k n).1)
  exact audible_clear b.pencil.domain b.zero nar rate vib (k 0).2

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
