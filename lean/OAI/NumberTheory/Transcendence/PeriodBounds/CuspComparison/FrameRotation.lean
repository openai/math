module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.EntropyTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action

/-! # Projection with a final frame
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

lemma tpLeft {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {α : Type*} {l : Filter α} {g : α → X} {x : X} {y : Y}
    {f : X → Y → Z} (cont : ContinuousAt (Function.uncurry f) (x,y))
    (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => f (g i) y) l (𝓝 (f x y)) :=
  cont.tendsto.comp (hg.prodMk_nhds tendsto_const_nhds)

variable [Digit]

open Matrix StateSpace
open scoped Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/- Euclidean preservation gives absolute determinant one. -/
omit [Digit] in
private lemma orth {g : Matrix ι ι ℝ}
    (h : ∀ x, massSq (g *ᵥ x) = massSq x) : |g.det| = 1 := by
  have q (x) : (g *ᵥ x) ⬝ᵥ (g *ᵥ x) = x ⬝ᵥ x := by
    simpa [massSq, dotProduct, pow_two] using h x
  have b (x y) : (g *ᵥ x) ⬝ᵥ (g *ᵥ y) = x ⬝ᵥ y := by
    have z := q (x+y)
    rw [mulVec_add] at z
    simp only [add_dotProduct, dotProduct_add, q] at z
    rw [dotProduct_comm (g *ᵥ y) (g *ᵥ x), dotProduct_comm y x] at z
    linarith
  have ortho : gᵀ * g = 1 := by
    ext i j
    have z := b (Pi.single i 1) (Pi.single j 1)
    rw [single_dotProduct] at z
    simpa [mul_apply, one_apply, mulVec_single, dotProduct, Pi.single_apply] using z
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs, one_pow, pow_two]
  simpa using congrArg Matrix.det ortho

omit [Digit] in
private lemma framed {r : Lights ι} {q : Query ι} (lens : Lens r q) {j g} (hg : g ∈ r j)
    {h : Matrix ι ι ℝ} (hh : |h.det| = 1) {R : ℝ} (hr : frost h ≤ R^2) :
    let H := (((1 : Matrix (StateBlocks j) (StateBlocks j) ℝ) ⊗ₖ h)*g)
    |H.det| = 1 ∧ L2Bound R H := by
  constructor
  · simp [det_kronecker, abs_mul, abs_pow, hh, orth (lens.aligned j g hg)]
  · intro v
    rw [← mulVec_mulVec]
    have h1 := block_size h (g *ᵥ v)
    rw [lens.aligned j g hg] at h1
    simpa [massSq] using h1.trans (mul_le_mul_of_nonneg_right hr (by unfold massSq; positivity))

variable [StateSpace.StepMotion]

def memoCost (R : ℝ) := (StepMotion.residual R).choose

private lemma hasMemo {j : ℕ} {H : Matrix (StateBlocks j × ι) (StateBlocks j × ι) ℝ} {R ε : ℝ} {p}
    (det : |H.det| = 1) (size : L2Bound R H) (batch : BatchCode H p) (he : 0 < ε) :
    ∀ᶠ n in atTop, EntropyTransportBound H (p n) (memoCost R) ε :=
  ((StepMotion.residual R).choose_spec.2 det size batch ε he).mono fun _ h => ⟨h⟩

variable [HeatFacts] [FeeFacts] [ActionFacts] [CoreFacts]
variable {A : Arena} [A.FlagInterpolation] [A.Fold]

def award (ι : Type) (t : Therm) (toll : ℝ → ℝ) (C d R : ℝ) :=
  poster t d R (memoCost R * Nat.card ι) (sparkFee toll t R C)

namespace Meter.Laws

variable {m : Meter A} {k toll} (L : Laws m k toll)
variable {t : Therm} {C R d : ℝ} {r : Lights ι} {q : Query ι}
variable {v : DepthState A ι k}
include L

omit [CoreFacts] [FeeFacts] in
private lemma win
    (lens : Lens r q) (seed : Seed m t k q v C)
    (hr : 1 ≤ R) (qR : ‖q‖ ≤ R) (hd : 0 < d)
    {h : Matrix ι ι ℝ} (det : |h.det| = 1) (bound : frost h ≤ R^2)
    {q' : ℕ → Query ι} (move : Tendsto q' atTop (𝓝 (frame q h)))
    (size : ∀ n, ‖q' n‖ ≤ R)
    {Q : ℕ → Type} [∀ n, Alphabet (Q n)] {w : ∀ n, Q n → ℂ}
    (sym : ∀ n, EvenList (w n)) (freq : ∀ n i, ‖w n i‖ ≤ d) :
    StableFee 2 t r h v (fun n a => m.fee t.u a (tone (ask (q' n)) (w n)))
      (award ι t toll C d R) := by
  intro j g hg
  let H := ((1 : Matrix (StateBlocks j) (StateBlocks j) ℝ) ⊗ₖ h)*g
  obtain ⟨h1,h2⟩ := framed lens hg det bound
  obtain ⟨G,spin,row⟩ := lens.turns j g hg
  have mat (x) : projectRows (frame q h) (H *ᵥ x) = G *ᵥ projectRows q x :=
    (frame_rows q (abs_pos.mp (by rw [det]; exact zero_lt_one)) g x).trans (row x)
  have batch := batch_code h1
  refine ⟨code H, batch, fun eps heps => ?_⟩

  obtain ⟨δ,hδ,ens⟩ := L.ensemble t j hd G spin
  have small : ∃ ε : ℝ, 0 < ε ∧ ‖frame q h‖ * ε < δ / 2 := by
    have lim : Tendsto (fun ε : ℝ => ‖frame q h‖ * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.const_mul ‖frame q h‖) (s := Set.Ioi 0) (a := 0))
    exact ((eventually_mem_nhdsWithin).and (lim.eventually
      (gt_mem_nhds (half_pos hδ)))).exists
  obtain ⟨ε,he,small⟩ := small
  filter_upwards [(dark ι k).eventually_radial, hasMemo h1 h2 batch he,
    Metric.tendsto_nhds.mp move _ (half_pos hδ)] with n dep carry near
  apply L.withPool
  intro Y _ s
  obtain ⟨f,fce,ferr⟩ := carry.predict q _ (q' n) G mat s
  refine (ens (r := R) (by positivity) _ f
    (lit_raw seed.heats dep) (fun x => (norm_ask q x).trans qR) (L.spark hr qR seed dep)
    (sym n) (freq n) ?_ fce ?_).trans ?_
  · intro yx j
    exact (norm_ask ..).trans (size n)
  · intro yx j
    refine (ferr yx j).trans ?_
    linarith only [near, small]
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right heps.le) (Real.sqrt_nonneg _)

omit L [HeatFacts] [StepMotion] in
private lemma moving (natural : NaturalPrefixActions r) (hv : Heats t v)
    {h : Matrix ι ι ℝ} (det : |h.det| = 1) {g} (tend : Tendsto g (atTop (α := ℕ)) (𝓝 h))
    {f : ∀ n, A (box ι n) → ℝ}
    (stable : StableFee 2 t r h v f C)
    (hf : ∀ n, Fee 2 (f n)) :
    ∀ᶠ n in atTop, f n (((bulb t r v).act (g n)).rho n) ≤ C + 1 := by
  let a := bulb t r v
  have dn : h.det ≠ 0 := abs_pos.mp (by rw [det]; exact zero_lt_one)
  have ca : Tendsto (fun n => a.act (g n)) atTop (𝓝 (a.act h)) :=
    tpLeft (continuousAt_act (h,a) dn) tend
  filter_upwards [fee_prefixProject det natural hv hf stable _ (by norm_num : (0:ℝ) < 1/2),
    Metric.tendsto_nhds.mp ca _ (by norm_num : (0:ℝ) < 1/4)] with n fee close
  have cd : dist ((a.act (g n)).rho n) ((a.act h).rho n) ≤ 1 / 4 :=
    ((lipschitz_restrict (radial n)).dist_le_mul (a.act _) (a.act _)).trans
      (by simpa only [NNReal.coe_one, one_mul] using close.le)
  have lip := (hf n).lip.dist_le_mul ((a.act (g n)).rho n) ((a.act h).rho n)
  rw [Real.dist_eq, abs_le, NNReal.coe_ofNat] at lip
  change f n ((a.act (g n)).rho n) ≤ _
  change f n ((a.act h).rho n) ≤ _ at fee
  linarith only [lip.2, cd, fee]

lemma rotate (lens : Lens r q) (seed : Seed m t k q v C)
    (hr : 1 ≤ R) (qR : ‖q‖ ≤ R) (hd : 0 < d)
    {S : Set (Matrix ι ι ℝ)} (cp : IsCompact S)
    (det : ∀ h ∈ S, |h.det| = 1) (bound : ∀ h ∈ S, frost h ≤ R^2)
    (size : ∀ h ∈ S, ‖frame q h‖ ≤ R) :
    ∀ᶠ n in atTop, ∀ h ∈ S, m.Quiet t.u (((bulb t r v).act h).rho n)
      (ask (frame q h)) d (award ι t toll C d R + 1) := by
  have : FirstCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℝ))
  apply uniform cp
  intro h hs g gs tend
  apply eventually_quiet hd.le
  intro Q _ w sym freq
  have dn : h.det ≠ 0 := abs_pos.mp (by rw [det h hs]; exact zero_lt_one)
  have win := L.win lens seed hr qR hd (det h hs) (bound h hs)
    ((continuousAt_frame q dn).tendsto.comp tend)
    (fun n => size _ (gs n)) sym freq
  exact moving lens.natural seed.heats (det h hs) tend win (fun n => L.is_fee ..)

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
