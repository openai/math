module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorVariation
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Sparse
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.WireEstimates
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Act

/-!
# From clarity at finite index to uniform continuity in cloud

*Arithmetic estimates* Lemma 11.3.

Given phases at each index and modes comparable to the reference
width scale R/tick, apply clarity to the entire script and its
inverse. This gives the faint relative variation (both directions)
at ultrafilter-almost all indices. Translate evaluations into
costs; identify the Mov matrices using traces. Thus apply the
rank distance estimate on strips: to ensure small distance there,
one adjusts the desired small rank fraction and tiny norm in the
variation. Remove the clipping. We get estimates uniform
in the sense of `Swell`. In particular `Ripple`.

 Uses earlier theory throughout: for example the Mov
arithmetic semantics and denotation lemmas (VolumeComparison.ArithmeticTests), thin
perturbation (PeriodBounds.CentroidCosts.Sparse), clipping inequalities (PeriodBounds.ResidueLength.QuadraticTails).
Clipping arguments also extensive in prior work, e.g.
Schanuel.Presentation.Perturbation.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems CompositeHeights PuiseuxBounds FourierGates VolumeComparison Puiseux
open OAI.NumberTheory.Transcendence.Schanuel Presentation Filter Real _root_.Topology
open scoped Matrix.Norms.L2Operator

namespace Wakeup

variable {A I : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    {B : I → Build A} {m : Option (Sheet A)} {V : I → Finset A} {a : Rig B}
    {L : ℕ} {σ : qbar →+* ℂ} {D : Set (Bool → ℝ)} {α β : ℝ}

section

/-! ### Cost transfer

Compare ModeEstimates/`DaCapo`, on splits.
-/

private lemma ratings {K X : Type} [Field K] [Fintype X] [DecidableEq X]
    (φ : K →+* qbar) (ℓ : PrescribedBranch K)
    {c ρ N δ R t : ℝ} {g : Air Bool K X}
    (h : Clarified ℓ.e σ ℓ.S c ρ N δ (R / t) (upU φ g)) (θ : Spin) :
    (ℓ.port (σ.comp φ) θ).Rated t (c * R) g := by
  have f := h.forward θ
  have i := h.inverse θ
  rw [← map_inv] at i
  rw [upU_val, absoluteM_up, evalM_up, ← mul_div_assoc] at f i
  refine ⟨⟨⟨f.1, .top⟩, ValuationType.on_arch.mpr f.2⟩, ⟨⟨i.1, .top⟩, ValuationType.on_arch.mpr i.2⟩⟩

/-- Clarity on a fleet at any given depth bound through a cloud. -/
private lemma on_cloud (clarity : Clarity)
    (compact : IsCompact D) (surf : ∀ S ∈ D, Surface m V a L σ S)
    (ha : 0 < α) (hb : 0 < β) (n : ℕ) :
    ∃ c > 0, ∀ {ρ N}, 0 < ρ → 0 < N →
      ∃ δ > 0, ∀ {K : Type} [Field K] (φ : K →+* qbar)
        (ℓ : PrescribedBranch K), ℓ.d = a.e → ℓ.S ∈ D →
        ∀ {ι : Type} (F : Pod ι) {R : ℝ}, 0 < R →
        ∀ (X : Reg ι) (g : Fleet Bool K X), Built m V a n α β R φ F X g →
          ∀ᶠ i in F.b.U,
            Clarified ℓ.e σ ℓ.S c ρ N δ (R / F.b.t i) (upU φ (g i)) := by
  obtain ⟨c, hc, h⟩ := clarity compact surf n ha hb
  refine ⟨c, hc, fun hp hn => ?_⟩
  obtain ⟨δ, hd, ev⟩ := h hp hn
  refine ⟨δ, hd, ?_⟩
  intro K _ φ ℓ hl hs ι F R hr X g hg
  have t0 : Tendsto F.b.t F.b.U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨F.b.t_zero, Eventually.of_forall F.b.t_pos⟩
  have large : Tendsto (fun i => R / F.b.t i) F.b.U atTop := by
    simp only [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp t0).const_mul_atTop hr
  -- cf. PeriodBounds.HodgeBounds.ModeEstimates.Stub e_eq_mesh
  rw [show ℓ.e = mesh a.e by rw [← hl]; funext b; cases b <;> rfl]
  filter_upwards [large.eventually ev, hg] with i ci hi
  exact ci _ hs _ (by simpa only [mul_div_assoc] using hi)

end

/-! ### Finite decomposition through a script in the cloud -/

private def Faint {X : Type} [Fintype X] [DecidableEq X]
    (c ρ N t : ℝ) (M : Matrix X X ℂ) :=
  ‖M‖ ≤ exp (c / t) ∧ ∃ R : Matrix X X ℂ,
    (R.rank : ℝ) ≤ ρ * Fintype.card X ∧ ‖M - 1 - R‖ ≤ exp (-N / t)

private lemma faint {K X : Type} [Field K] [Fintype X] [DecidableEq X]
    (φ : K →+* qbar) (ℓ : PrescribedBranch K)
    {c ρ N δ R t : ℝ} {g : Air Bool K X}
    (h : Clarified ℓ.e σ ℓ.S c ρ N δ (R / t) (upU φ g))
    {u v : Spin} (near : dist u v ≤ δ) :
    Faint ((2*c)*R) ρ (N*R) t
      ((ℓ.port (σ.comp φ) u).evalM (g⁻¹).val * (ℓ.port (σ.comp φ) v).evalM g.val) := by
  constructor
  · have e := ValuationType.on_arch.mp (ratings φ ℓ h u).2.cost
    have f := ValuationType.on_arch.mp (ratings φ ℓ h v).1.cost
    rw [two_mul, add_mul, add_div, exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul e f (norm_nonneg _) (exp_pos _).le)
  · obtain ⟨P, Q, eq, rank, -, small⟩ := h.cross u v near
    rw [← map_inv, upU_val, upU_val, evalM_up, evalM_up] at eq
    refine ⟨P, rank, ?_⟩
    convert small using 1
    · congr 1
      exact sub_eq_iff_eq_add'.mpr eq
    · rw [← neg_mul, mul_div_assoc]

private lemma through (clarity : Clarity)
    (compact : IsCompact D) (surf : ∀ S ∈ D, Surface m V a L σ S)
    (ha : 0 < α) (hb : 0 < β) (n : ℕ) :
    ∃ c > 0, ∀ {ρ N}, 0 < ρ → 0 < N →
      ∃ δ > 0, ∀ {K : Type} [Field K] (φ : K →+* qbar)
        (ℓ : PrescribedBranch K), ℓ.d = a.e → ℓ.S ∈ D →
        ∀ {ι : Type} (F : Pod ι) {R : ℝ}, 0 < R →
        ∀ (X : Reg ι) (s : Script (Fleet Bool K) X), s.depth ≤ n →
        s.All (Built m V a L α β R φ F) →
        ∀ u v : ι → Spin, (∀ᶠ i in F.b.U, dist (u i) (v i) ≤ δ) →
        ∀ᶠ i in F.b.U, Faint (c * R) ρ (N * R) (F.b.t i)
          ((s.eval (ℓ.play F.b (σ.comp φ) u)).back i *
            (s.eval (ℓ.play F.b (σ.comp φ) v)).mat i) := by
  obtain ⟨c, hc, h⟩ := on_cloud clarity compact surf ha hb (L+n)
  refine ⟨2*c, by positivity, ?_⟩
  intro ρ N hp hn
  obtain ⟨δ, hd, h⟩ := h hp hn
  refine ⟨δ, hd, ?_⟩
  intro K _ φ ℓ hl hS ι F R hr X s depth hs u v near
  specialize h φ ℓ hl hS F hr
  have built : Built m V a (L+n) α β R φ F X s.fleet := by
    unfold Built at hs
    filter_upwards [Script.eventually_all.mpr hs] with i hi
    exact (splice_fleet s i φ hi).mono (by omega)
  have trace (w : ι → Spin) := Script.eventually_traces_pilot (s := s) (m := F.b.arch)
    (p := fun i => ℓ.port (σ.comp φ) (w i)) (c := c*R) (by
      refine hs.imp ?_
      intro Y g hg
      have bg : Built m V a (L+n) α β R φ F Y g := hg.mono fun _ i => i.mono (by omega)
      filter_upwards [h Y g bg] with i hi
      exact ratings φ ℓ hi _)
  filter_upwards [h X s.fleet built, near, trace u, trace v] with i hi di ui vi
  have f := faint φ ℓ hi di
  rw [← ui.2.2, ← vi.2.1] at f
  exact f

/-! ### Strips and clipping -/

open ShiftedLattice
attribute [local instance] clipTail

section
variable {ι : Type} [OperatorBounds] (F : Pod ι) {X : Reg ι}

omit [OperatorBounds] in
private lemma tariff {M : Mats X.toFrame X.toFrame} {c ρ N : ℝ}
    (h : ∀ᶠ i in F.b.U, Faint c ρ N (F.b.t i) (M i)) :
    F.C.Tariff M c ∧
      ∃ P : Mats X.toFrame X.toFrame,
        (∀ b > ρ, ∀ᶠ i in F.C.U, ((P i).rank : ℝ) / X.dim i ≤ b) ∧
        F.C.Tariff (M - 1 - P) (-N) := by
  choose! P p using fun i (hi : Faint c ρ N (F.b.t i) (M i)) => hi.2
  refine ⟨.of_on (h.mono fun i hi => ValuationType.on_arch.mpr hi.1), P, fun b hb => ?_, .of_on ?_⟩
  · exact h.mono fun i hi => ((div_le_iff₀ (X.dim_pos i)).mpr (p i hi).1).trans hb.le
  · exact h.mono fun i hi => ValuationType.on_arch.mpr (p i hi).2

private lemma strip_ineq {c ρ s : ℝ}
    (g k : Mov (F.safe X) (F.safe X))
    (h : ∀ᶠ i in F.b.U, Faint c ρ (2*s) (F.b.t i) (g.back i * k.mat i))
    (h' : ∀ᶠ i in F.b.U, Faint c ρ (2*s) (F.b.t i) (k.back i * g.mat i))
    (x : F.H X) (hx : Strip x (hallO F.C _) s) :
    dist (g.act F.C x) (k.act F.C x) ^ 2 ≤ 2 * ρ * (2*s + c)^2 := by
  rw [← g.inv.dist_act, Mov.act_inv_act, ← Mov.act_seq, dist_comm]
  let t := k.seq g.inv
  obtain ⟨f, _, rk, e⟩ := tariff F (M := t.mat) h
  obtain ⟨b, _, rk', e'⟩ := tariff F (M := t.back) h'
  have strip : Strip x.point (roomO F.C _) s := hx
  exact t.toTwist.rank_dist_strip (C := F.C) (X := F.safe X)
    (t.active F.C) strip f b rk e rk' e'

end

private lemma estimate [OperatorBounds] (clarity : Clarity)
    (compact : IsCompact D) (surf : ∀ S ∈ D, Surface m V a L σ S)
    (ha : 0 < α) (hb : 0 < β) (n : ℕ) {ε M : ℝ} (he : 0 < ε) (hm : 0 < M) :
    ∃ δ > 0, ∀ {K : Type} [Field K] (φ : K →+* qbar)
      (ℓ : PrescribedBranch K), ℓ.d = a.e → ℓ.S ∈ D →
      ∀ {ι : Type} (F : Pod ι) {R : ℝ}, 0 < R →
      ∀ (X : Reg ι) (s : Script (Fleet Bool K) X), s.depth ≤ n →
      s.All (Built m V a L α β R φ F) →
      ∀ u v : ι → Spin, (∀ᶠ i in F.b.U, dist (u i) (v i) ≤ δ) →
      ∀ x : F.H X, dist (ℓ.action F (σ.comp φ) s x u) (ℓ.action F (σ.comp φ) s x v)
        ≤ ε * R + 2 * dist x (clip x (hallO F.C _) (M*R)) := by
  obtain ⟨c, hc, h⟩ := through clarity compact surf ha hb n
  let ρ := ε^2 / (2 * (2*M+c)^2)
  obtain ⟨δ, hd, ff⟩ := h (show 0 < ρ by unfold ρ; positivity)
    (show 0 < 2*M by positivity)
  refine ⟨δ, hd, ?_⟩
  intro K _ φ ℓ hl hs ι F R hr X s depth b u v near x
  specialize ff φ ℓ hl hs F hr X s depth b
  rw [mul_assoc (2:ℝ) M R] at ff
  let y := clip x (hallO F.C _) (M*R)
  let g (w : ι → Spin) : Mov (F.safe X) (F.safe X) :=
    s.eval (ℓ.play F.b (σ.comp φ) w)
  have d := strip_ineq F (g u) (g v) (ff u v near)
    (ff v u (near.mono fun _ hi => (dist_comm ..).trans_le hi))
    y (clip_strip _ _ (by positivity))
  have factor : 2 * ρ * (2*(M*R)+c*R)^2 = (ε*R)^2 := by
    rw [← mul_assoc (2:ℝ), ← add_mul]
    unfold ρ
    field_simp
  rw [factor] at d
  change dist ((g u).act F.C x) ((g v).act F.C x) ≤ ε * R + 2 * dist x y
  refine (dist_triangle4 _ ((g u).act F.C y) ((g v).act F.C y) _).trans ?_
  rw [Mov.dist_act, Mov.dist_act, dist_comm y x]
  linarith only [le_of_sq_le_sq d (by positivity)]
private lemma fluid {ι : Type} {Y : Type*} [MetricSpace Y] {U : Ultrafilter ι}
    {f : (ι → Spin) → Y}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ u v : ι → Spin, (∀ᶠ i in U, dist (u i) (v i) ≤ δ) →
      dist (f u) (f v) < ε) :
    Fluid U f where
  continuous := Metric.continuous_iff.mpr fun _ ε he => by
    obtain ⟨δ, hd, step⟩ := h ε he
    exact ⟨δ, hd, fun _ near => step _ _ (Eventually.of_forall fun _ => near.le)⟩
  agrees ht := by
    refine dist_le_zero.mp (le_of_forall_gt_imp_ge_of_dense ?_)
    intro ε he
    obtain ⟨δ, hd, step⟩ := h ε he
    exact (step _ _ (ht.eventually (Metric.closedBall_mem_nhds _ hd))).le

private theorem swell (clarity : Clarity) : Swell where
  wave := by
    intro _ A I _ _ _ B m V a L σ D compact surf α β ha hb n ε he
    let t : ℝ := n / (ε / 4)
    have ht : 0 ≤ t := by unfold t; positivity
    let M : ℝ := t*n + 1
    have hm : 0 < M := by unfold M; positivity
    obtain ⟨δ, hd, step⟩ := estimate clarity compact surf ha hb n (half_pos he) hm
    refine ⟨δ, hd, ?_⟩
    intro K _ φ ℓ hl hs ι F R hr
    constructor
    · intro X s b x
      refine fluid fun r rp => ?_
      have tends := (tendsto_clip x (hallO F.C _)).comp (tendsto_id.atTop_mul_const hr)
      obtain ⟨m', hm', small⟩ := ((eventually_gt_atTop 0).and
        (Metric.tendsto_nhds.mp tends (r/4) (by positivity))).exists
      obtain ⟨d, hd', mov⟩ := estimate clarity compact surf ha hb s.depth
        (show 0 < r / 2 / R by positivity) hm'
      refine ⟨d, hd', fun u v near =>
        (mov φ ℓ hl hs F hr X s le_rfl b u v near x).trans_lt ?_⟩
      rw [div_mul_cancel₀ _ hr.ne', dist_comm x]
      change dist (clip x (hallO F.C _) (m'*R)) x < r/4 at small
      linarith only [small]
    · intro X s b depth x rapid u v near
      refine (step φ ℓ hl hs F hr X s depth b u v near x).trans ?_
      rw [← tail_fee x _ (mul_nonneg hm.le hr.le)]
      have loss := rapid.strike t ht (show t * (n * R) ≤ M * R by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le)
      have : (n : ℝ) * R / (1 + t) ≤ ε / 4 * R := by
        rw [mul_div_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ hr.le
        rw [div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ (by positivity)]
        exact le_add_of_nonneg_left (by positivity)
      linarith only [loss, this]
  rated := by
    intro A I _ _ _ B m V a L σ D compact surf α β ha hb
    obtain ⟨c, hc, h⟩ := on_cloud clarity compact surf ha hb L
    obtain ⟨δ, -, h⟩ := h one_pos one_pos
    refine ⟨c, hc, ?_⟩
    intro K _ φ ℓ hl hs ι F R hr X g hg
    exact (h φ ℓ hl hs F hr X g hg).mono fun _ hi => ratings φ ℓ hi

end Wakeup

public theorem Swell.of_prerequisites (clarity : Clarity) : Swell :=
  Wakeup.swell clarity

public theorem Ripple.of_prerequisites (swell : Swell) : Ripple where
  wave := by
    intro _ A I _ _ _ B m V a L σ S surf
    exact swell.wave (s := {S}) isCompact_singleton (by simpa)
  rated := by
    intro A I _ _ _ B m V a L σ S surf
    exact swell.rated (s := {S}) isCompact_singleton (by simpa)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
