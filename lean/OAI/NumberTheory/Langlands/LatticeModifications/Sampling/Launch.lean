module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SamplingResonance
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune.Scale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Amplitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.AdmissionTicket
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Resonance
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.PieceAmple.Rings
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Admission
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.ChinookClosure

/-!
# Deploying the sampler

Starting with a model meeting geometric conditions, and sampling
at specified tags or in the scaling regime.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall Filter _root_.Topology
open scoped AG.Concrete LatticeModifications.Concrete

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
    {D : Setting R} {r : Reading D O} {d : ℕ} {N : Precision S} {F : FieldOver R.toGround}

/-- Selection and cutting hypotheses. -/
structure SamplingCuts {T : Trait S} {M : Model O T}
    (r : Reading D O) {s : M.deck.special.gd.Pixel} (H : Hasse s d) : Prop where
  dim : d = Nat.card S.Rung
  pos : 0 < d
  selection : ∀ x ∈ s.set, ∃ G ∈ irreducibleComponents _, x ∈ G ∧ G ⊆ s.set
  proper : H.Proper (S.overhead O.level)
  accessibility : H.BasicCut
  ample : ∃ (L : EPicR s.gd) (a : ℝ), r.PieceAmple s L ∧ 0 < a ∧ H.line = a • L

section
variable {T : Trait S} {M : Model O T}

omit [NeZero O.level] in
/-- One can select any union of components. -/
theorem can_select (valid : M.Valid)
    {U : Set (Set M.deck.special.space.Pt)} (h : U ⊆ irreducibleComponents _) :
    ∃ s : M.deck.special.gd.Pixel, s.set = ⋃ C ∈ U, C := by
  have := landAPI S
  have := chartedAPI R.k
  have := chartDim R.k
  have x := valid.charted.pullback valid.layer.habit.chart_sp valid.layer.charted M.deck.cart
  have := x.noetherian
  have f : U.Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset h
  refine ⟨⟨_, f.isClosed_biUnion (fun C hC =>
    isClosed_of_mem_irreducibleComponents C (h hC)), GD.Stable.iUnion fun C =>
      GD.Stable.iUnion fun hC a => ?_⟩, rfl⟩
  have g := (LandAPI.fresh M.deck.special.act).stable_component x (h hC)
  refine ⟨g a, ?_⟩
  have := g (ptMap M.deck.special.gd.inv a)
  cases a
  simpa using this

/-- Once altitude and model are fixed, sufficiently high precision suffices.
Then *any* cutting system as here and any localization tube can be handled.

Also see `resonance` if wanting a looser precision known to be enough
for this model (`M.Loose N`). -/
theorem launch (altitude : S.Altitude O.level) (cylinder : M.Cylinder) :
    ∃ d₀ : ℕ, ∀ N : Precision S, Crewed.Deep N d₀ →
      ∀ {D : Setting R} (r : Reading D O)
        {d} {s : M.deck.special.gd.Pixel} (H : Hasse s d),
        SamplingCuts r H →
          ∀ {F : FieldOver R.toGround} (Z : Set (M.deck.space F.ring)),
            M.deck.Clings Z s →
              CutSetup r N H Z ∧ ∃ k : Ledger H r, Resonance N Z k := by
  obtain ⟨valid, ⟨d₀, loose⟩, -⟩ := Model.admission M cylinder
  refine ⟨d₀, ?_⟩
  intro N deep D r d s H cuts F Z tube
  have setup : CutSetup r N H Z := by
    refine ⟨valid, loose deep, altitude, cuts.dim, cuts.pos, cuts.selection, cuts.proper,
      cuts.accessibility, ?_, tube⟩
    obtain ⟨_, _, amp, pos, eq⟩ := cuts.ample
    rw [eq]
    have := landAPI S
    have := chartedAPI R.k
    intro _ _ bg
    exact amp.rings (valid.charted.pullback valid.layer.habit.chart_sp valid.layer.charted
      M.deck.cart) pos bg
  exact ⟨setup, resonance r N H Z setup⟩

variable {s : M.deck.special.gd.Pixel} {H : Hasse s d}
    {Z : Set (M.deck.space F.ring)} {k : Ledger H r}

/-- Specify the field and tags and tube. Under the sampling hypotheses this
gives an activation as needed for reading points, checking potentials etc.,
with the list guarantee. -/
theorem Resonance.fixed_standard (res : Resonance N Z k) (valid : M.Valid)
    (t : unitBall F.K) (ht : 0 < -Real.log ‖t‖)
    (q : S.Panel → unitBall F.K) (hq : ∀ i, ‖q i‖ < 1)
    (precision : ∀ i, ‖q i - T.eval t i‖ ≤ ‖Precision.power t (N i)‖) :
    ∃ ct : M.deck.Activation r (Scene.standard S F q hq), ct.t = t ∧ Tuned ct N ∧
      ∀ ξ, 0 < ξ → ∀ ε, 0 < ε → ∃ c D₀, 0 < c ∧ c < D₀ ∧
        ∀ᶠ j in 𝓝[>] (0 : ℝ), ∃ L, HeardList Z k ct ξ ε c D₀ j L := by
  have e := Tune.tuned (F := F) T N t q hq precision
  obtain ⟨ct, rfl⟩ := Model.offerActivation valid ht e r
  exact ⟨ct, rfl, e, res.fixed ct e⟩

end

variable {M : Model O (0 : Trait S)}
    {s : M.deck.special.gd.Pixel} {H : Hasse s d}
    {Z : Set (M.deck.space F.ring)} {k : Ledger H r}

/-- Now in the shallow scale regime, with coordinates specified for the
given tags and actual trait parameter. Depths c and D₀, ξ and values in
the list guarantee, tube, etc., all in normalized units.

Use e.g. `Tune.tilt_fits` for the tilt field.
-/
theorem Resonance.scale_standard (res : Resonance N Z k) (valid : M.Valid)
    (fits : Tune.FitsScales (R := R) F)
    (t : unitBall F.K) (ht : ‖t‖ ∈ Set.Ioo 0 1)
    (ξ : ℝ) (hξ : 0 < ξ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (c D₀ j₀ : ℝ) (B : ℕ), 0 < c ∧ c < D₀ ∧ 0 < j₀ ∧
      ∀ (a : unitBall F.K), ‖a‖ ∈ Set.Ioo 0 1 →
        ∀ (q : S.Panel → unitBall F.K), (∀ i, ‖q i‖ < 1) →
        (∀ i, ‖q i‖ ≤ ‖a‖ ^ B) → (∀ i, N i = none → q i = 0) →
        ∃ (σ : F.K ≃ₐ[R.k] F.K)
          (q' : S.Panel → unitBall F.K) (hq' : ∀ i, ‖q' i‖ < 1)
          (ct : M.deck.Activation r (Scene.standard S F q' hq')),
          (∀ x, ‖σ x‖ = ‖x‖ ^ (Real.log ‖t‖ / Real.log ‖a‖)) ∧
          σ a = ct.t ∧ (∀ i, σ (q i) = q' i) ∧ ‖ct.t‖ = ‖t‖ ∧ Tuned ct N ∧
          ∀ j ∈ Set.Ioo 0 j₀, ∃ L, HeardList Z k ct ξ ε c D₀ j L := by
  have ht' : 0 < -Real.log ‖t‖ := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  obtain ⟨c, D₀, b, c0, lt, ev⟩ := res.scale t ht' (Scene.residual S F) ξ hξ ε hε
  obtain ⟨B, fits⟩ := fits N t ht b
  obtain ⟨j₀, j₀_pos, ev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  refine ⟨c, D₀, j₀, B, c0, lt, j₀_pos, fun a ha q hq deep exact' => ?_⟩
  obtain ⟨σ, a', q', hq', norm, s_eq, q_eq, t_eq, pos, e, close, near⟩ :=
    fits a ha q hq deep exact'
  obtain ⟨ct, rfl⟩ := Model.offerActivation valid pos e r
  exact ⟨σ, q', hq', ct, norm, s_eq, q_eq, t_eq, e, fun _ hj =>
    ev hj _ ct e close near⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
