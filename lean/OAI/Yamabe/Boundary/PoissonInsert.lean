module

public import OAI.Yamabe.Boundary.JointJetExtension
public import OAI.Yamabe.Sobolev.Order
public import OAI.Yamabe.Boundary.JetDef
import OAI.Yamabe.Boundary.TorusJetTrace
import OAI.Yamabe.Sobolev.Eval
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import OAI.Yamabe.Sobolev.HartleyKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.Yamabe.Boundary.PoissonSymbol
public import OAI.Yamabe.Boundary.TransmissionFlat
import OAI.Yamabe.Boundary.JetPeriodization
public import OAI.Yamabe.Manifolds.FramedBundle.NormalJets
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Manifolds.FramedBundle.BoundaryTrace
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
Exponential extension in collar coordinates.
-/

public section
noncomputable section
namespace Yamabe.Boundary.Poisson

open Sobolev TorusJet Manifolds Filter Set
open scoped ContDiff Topology

local notation "T" => UnitAddTorus (Fin 3)
variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure ExtensionProfile (t : Tube X T) (r : ℝ) where
  d : ℝ
  pos : 0 < d
  narrow : d < t.width
  small : d ≤ 1/4
  χ : ℝ → ℝ
  φ : ℝ → ℝ
  hc : Cut χ
  hp : Profile φ
  exp : ∀ s ∈ times t.side, |s| ≤ d → ∀ k,
    χ s * φ (mu k * s) = Real.exp (r * mu k * s)

variable {t : Tube X T} {r : ℝ}

lemma exists_setup (hs : t.side ≠ .both)
    (hr : r = if t.side = .neg then 1 else -1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ExtensionProfile t r, a.d < δ := by
  obtain ⟨d, hd, hd'⟩ := exists_between
    (lt_min hδ (lt_min t.width_pos (show (0:ℝ) < 1/4 by norm_num)))
  simp only [lt_min_iff] at hd'
  obtain ⟨χ, hc, hχ⟩ := exists_cut
  obtain ⟨φ, hp, hφ⟩ := exists_profile_exp r (by rw [hr]; split <;> simp)
  refine ⟨⟨d, hd, hd'.2.1, hd'.2.2.le, χ, φ, hc, hp, ?_⟩, hd'.1⟩
  intro s h1 h2 k
  have : r * s ≤ 0 := by
    rw [hr]
    generalize t.side = side at *
    cases side
    · simpa [times] using h1
    · simpa [times] using h1
    · contradiction
  rw [hχ _ (h2.trans hd'.2.2.le), one_mul, hφ, mul_assoc]
  rw [mul_left_comm]
  exact (mul_nonpos_of_nonneg_of_nonpos (mu_pos k).le this).trans zero_le_one

namespace ExtensionProfile

variable (a : ExtensionProfile t r)

structure SupportedCutoff (κ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ κ
  bound : ∀ s ∈ tsupport κ, |s| ≤ a.d

lemma SupportedCutoff.der {a : ExtensionProfile t r} {κ : ℝ → ℝ} (hk : a.SupportedCutoff κ) :
    a.SupportedCutoff (deriv κ) where
  smooth := ContDiff.deriv' (by simpa using hk.smooth)
  bound _ h := hk.bound _ (tsupport_deriv_subset h)

lemma exists_good : ∃ κ : ℝ → ℝ, a.SupportedCutoff κ ∧ ∀ᶠ s in 𝓝 0, κ s = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨a.d/2, a.d, half_pos a.pos, half_lt_self a.pos⟩
  refine ⟨b, ⟨b.contDiff, ?_⟩, b.eventuallyEq_one⟩
  rw [b.tsupport_eq]
  simp [b]

def extL (m : ℕ) : Edge m E →L[ℝ] Bulk m E :=
  extend a.hc a.hp m

variable {m : ℕ} [HighOrder m]

private lemma slice (y : Edge m E) (k : Fin 3 → ℤ)
    {s : ℝ} (hs : s ∈ times t.side) (hd : |s| ≤ a.d) :
    Sobolev.hartleyCoefficient (fun z => (a.extL m y).eval (periodize (s,z))) k =
      Real.exp (r * mu k * s) • y.coef k := by
  refine (row_eq_hartleyCoefficient (le_trans (by decide) (high_order m)) (extend a.hc a.hp m y) k s).symm.trans ?_
  rw [row_extend _ _ _ _ _ ((hd.trans a.small).trans_lt (by norm_num)), a.exp s hs hd]

private lemma hartleyCoefficient_near {κ : ℝ → ℝ} (hk : ∀ᶠ s in 𝓝 0, κ s = 1)
    (y : Edge m E) {f : TorusCylinder → E}
    (hf : ∀ z ∈ t.domain, f z = κ z.1 • (a.extL m y).eval (periodize z))
    (k : Fin 3 → ℤ) :
    (fun s => Sobolev.hartleyCoefficient (fun z => f (s,z)) k) =ᶠ[𝓝[times t.side] 0]
      fun s => Real.exp (r * mu k * s) • y.coef k := by
  have hd : ∀ᶠ s in 𝓝 0, |s| < a.d :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using a.pos)
  filter_upwards [self_mem_nhdsWithin, hd.filter_mono nhdsWithin_le_nhds,
    hk.filter_mono nhdsWithin_le_nhds] with s hs hds hks
  rw [← a.slice y k hs hds.le]
  congr 2
  ext z
  have hdom : (s,z) ∈ t.domain := by
    rw [Tube.domain, Tube.span, span_side _ t.width_pos]
    exact ⟨⟨abs_lt.mp (hds.trans a.narrow), hs⟩, trivial⟩
  simpa [hks] using hf (s,z) hdom

lemma jet0 {κ : ℝ → ℝ} (hk : ∀ᶠ s in 𝓝 0, κ s = 1)
    (y : Edge m E) {f : TorusCylinder → E}
    (hf : ∀ z ∈ t.domain, f z = κ z.1 • (a.extL m y).eval (periodize z)) :
    Jet.coeff t.side f 0 = y.coef := by
  rw [Jet.coeff_zero_order]
  funext k
  simpa using (a.hartleyCoefficient_near hk y hf k).eq_of_nhdsWithin (zero_mem_times _)

lemma jet1 {κ : ℝ → ℝ} (hk : ∀ᶠ s in 𝓝 0, κ s = 1)
    (y : Edge (m+1) E) {f : TorusCylinder → E}
    (hf : ∀ z ∈ t.domain, f z = κ z.1 • (a.extL (m+1) y).eval (periodize z)) :
    Jet.coeff t.side f 1 = (r • muDrop m y).coef := by
  funext k
  rw [Jet.coeff, iteratedDerivWithin_one, Modes.coef_smul, Pi.smul_apply, coef_muDrop,
    smul_smul]
  have hd := (((hasDerivAt_id' (0 : ℝ)).const_mul (r * mu k)).exp.smul_const
    (y.coef k))
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at hd
  have hu : UniqueDiffOn ℝ (times t.side) := by
    cases t.side
    · exact uniqueDiffOn_Iic _
    · exact uniqueDiffOn_Ici _
    · exact uniqueDiffOn_univ
  exact (hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    (a.hartleyCoefficient_near hk y hf k) (zero_mem_times _)).derivWithin (hu _ (zero_mem_times _))

private lemma eval_single (k : Fin 3 → ℤ) (v : E)
    {s : ℝ} (hs : s ∈ times t.side) (hd : |s| ≤ a.d) :
    (fun z => (a.extL m (Modes.single k v)).eval (periodize (s,z))) =
      fun z => cas k z • Real.exp (r * mu k * s) • v := by
  refine hartleyCoefficient_ext ?_ ((continuous_cas k).smul continuous_const) ?_
  · refine ((a.extL m (Modes.single k v)).continuous_eval ?_).comp
      (f := fun z => periodize (s,z)) ?_
    · rw [Fintype.card_fin]
      exact lt_of_lt_of_le (b := 16) (by norm_num) (by exact_mod_cast high_order m)
    · refine continuous_pi (fun i => ?_)
      cases i using Fin.cases
      · simp only [periodize_zero]; exact continuous_const
      · simp only [periodize_succ]; exact continuous_apply _
  · funext l
    rw [a.slice _ _ hs hd, hartleyCoefficient_smul_const]
    simp only [hartleyCoefficient_cas]
    split
    · subst l; simp
    · rename_i h
      simp [Modes.coef_single_of_ne h]

end ExtensionProfile

@[expose] def wave (r : ℝ) (κ : ℝ → ℝ) (k : Fin 3 → ℤ) (z : TorusCylinder) : ℝ :=
  κ z.1 * Real.exp (r * mu k * z.1) * cas k z.2

lemma ExtensionProfile.eval_wave (a : ExtensionProfile t r) {m : ℕ} [HighOrder m]
    {κ : ℝ → ℝ} (hk : a.SupportedCutoff κ)
    (k : Fin 3 → ℤ) (v : E) {z : TorusCylinder} (hz : z ∈ t.domain) :
    κ z.1 • (a.extL m (Modes.single k v)).eval (periodize z) =
      wave r κ k z • v := by
  by_cases h : κ z.1 = 0
  · simp [wave, h]
  rw [show z = (z.1,z.2) from rfl,
    congrFun (a.eval_single k v (dom_subset_slab t hz).1
      (hk.bound _ (subset_tsupport _ h))) z.2]
  simp only [wave, smul_smul]
  rw [mul_comm (cas _ _), ← mul_assoc]

end Yamabe.Boundary.Poisson

end
end
end OAI

namespace OAI

/-!
A separated exponential in cylindrical coordinates.
-/

public section
noncomputable section
namespace Yamabe.Boundary.Poisson

open Sobolev Manifolds

private def freqL (k : Fin 3 → ℤ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let l : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    ⟨⟨freq k, by simp [freq, mul_add, Finset.sum_add_distrib]⟩, by
      intro r x
      change freq k (r • x) = r * freq k x
      simp [freq, Finset.mul_sum, mul_left_comm]⟩
  l.toContinuousLinearMap

private lemma cas_chart (k : Fin 3 → ℤ) (y : UnitAddTorus (Fin 3)) :
    HasFDerivAt (fun v => cas k (torusQuotient v + y))
      (cas (-k) y • freqL k) 0 := by
  have he : (fun v => cas k (torusQuotient v + y)) = fun v =>
      cas k y * Real.cos (freqL k v) + cas (-k) y * Real.sin (freqL k v) := by
    ext v
    rw [add_comm, cas_add_twrap]
    rfl
  rw [he]
  have hl := (freqL k).hasFDerivAt (x := 0)
  simpa using! (hl.cos.const_mul (cas k y)).add (hl.sin.const_mul (cas (-k) y))

lemma wave_chart (r : ℝ) {κ : ℝ → ℝ} (hk : Differentiable ℝ κ)
    (k : Fin 3 → ℤ) (z : TorusCylinder)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ∃ L : (ℝ × (Fin 3 → ℝ)) →L[ℝ] E,
      HasFDerivAt (fun x => wave r κ k (x.1, torusQuotient x.2 + z.2) • v) L (z.1, 0) ∧
      L (1,0) = (wave r κ k z * (r * mu k) + wave r (deriv κ) k z) • v ∧
      ∀ w, L (0,w) = wave r κ (-k) z • freq k w • v := by
  have hn := (hk z.1).hasDerivAt.mul ((hasDerivAt_id' z.1).const_mul (r * mu k)).exp
  have ht := cas_chart k z.2
  let x : ℝ × (Fin 3 → ℝ) := (z.1,0)
  have hn' := hn.hasFDerivAt.comp (f := Prod.fst) x hasFDerivAt_fst
  have ht' := ht.comp (f := Prod.snd) x hasFDerivAt_snd
  have h := (hn'.mul ht').smul_const v
  refine ⟨_, h, ?_, ?_⟩
  · simp [wave, x]
    congr 1
    ring
  · intro w
    simp [wave, x]
    rw [smul_smul, ← mul_assoc _ (cas _ _)]
    rfl

end Yamabe.Boundary.Poisson

end
end
end OAI

namespace OAI

public section
noncomputable section
namespace Yamabe.Boundary.Poisson

open Sobolev Manifolds TorusCap Filter Set Topology Transmission

variable
  {X E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {t : Tube X (UnitAddTorus (Fin 3))}

lemma flat_wave (σ : Fin 4 → E →L[ℝ] F)
    (r : ℝ) {κ : ℝ → ℝ} (hk : Differentiable ℝ κ)
    (k : Fin 3 → ℤ) (v : E)
    {f : TorusCylinder → E} (hf : ∀ z ∈ t.domain, f z = wave r κ k z • v)
    {z : TorusCylinder} (hz : z ∈ t.domain) :
    flatD σ t.side f z =
      wave r κ k z • (r * mu k) • σ 0 v +
      wave r κ (-k) z • tangential σ k v +
      wave r (deriv κ) k z • σ 0 v := by
  obtain ⟨L, hL, hn, ht⟩ := wave_chart r hk k z v
  have hc : coord z z = (z.1,0) := by
    change (z.1, Manifolds.coord z.2 z.2) = _
    simp [coord_torus]
  have hs := dom_subset_slab t hz
  have hw : z.1 ∈ Ioo (-t.width) t.width := by
    rw [Tube.domain, Tube.span, span_side _ t.width_pos] at hz
    exact hz.1.1
  have hfld : diffWithin f (slab t.side) z = L := by
    rw [diffWithin]
    refine HasFDerivWithinAt.fderivWithin ?_ (ud_slab t.side z hs)
    rw [hc]
    have hwidth : ∀ᶠ x : ℝ × (Fin 3 → ℝ) in 𝓝 (z.1,0), x.1 ∈ Ioo (-t.width) t.width :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hw)
    change HasFDerivWithinAt (fun x : ℝ × (Fin 3 → ℝ) => f (x.1, torusQuotient x.2 + z.2)) _ _ _
    refine hL.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hwidth.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx'
      apply hf
      rw [Tube.domain, Tube.span, span_side _ t.width_pos]
      refine ⟨⟨hx, ?_⟩, trivial⟩
      obtain ⟨y, hy, rfl⟩ := hx'
      exact hy.2.1
    · apply hf
      exact ⟨hz.1, trivial⟩
  simp only [flatD, dn, dt, hfld, hn, ht, map_add, map_smul, add_smul, mul_smul, tangential_apply,
    Finset.smul_sum]
  exact add_right_comm ..

end Yamabe.Boundary.Poisson

end
end
end OAI

namespace OAI

/-!
The Poisson operator on manifold collars.
-/

public section
noncomputable section
namespace Yamabe.Boundary.Poisson.ExtensionProfile

open Sobolev Manifolds Filter Set Topology Transmission

local notation "T" => UnitAddTorus (Fin 3)

variable {X : Type} [TopologicalSpace X] [Space X] [Domain X] [CompactSpace X]
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {t : Tube X T} {V : FramedVectorBundle X T E} {W : FramedVectorBundle X T F}
  {r : ℝ} (a : ExtensionProfile t r)

def op (κ : ℝ → ℝ) (V : FramedVectorBundle X T E) (m : ℕ) :
    Trace m E →L[ℝ] V.bundle.SobolevSections m :=
  (V.insertModes t m κ).comp (a.extL m)

variable {κ : ℝ → ℝ}

omit [TopologicalSpace X] [Space X] [Domain X] [CompactSpace X] in
private theorem smooth (hk : a.SupportedCutoff κ) : Smooth ⊤ κ := Smooth.of_contDiff hk.smooth

omit [TopologicalSpace X] [Space X] [Domain X] [CompactSpace X] in
private theorem tsub (hk : a.SupportedCutoff κ) : tsupport κ ⊆ Ioo (-t.width) t.width :=
  fun _ hs => abs_lt.mp ((hk.bound _ hs).trans_lt a.narrow)

private def strip : Set X :=
  t.embedding '' {z | z ∈ t.domain ∧ |z.1| ≤ a.d}

omit [CompactSpace X] in
private theorem closed (ht : t.Regular) : IsClosed a.strip := by
  have dc : IsCompact {z : TorusCylinder | z ∈ t.domain ∧ |z.1| ≤ a.d} := by
    have h : IsClosed (times t.side) := by
      cases t.side
      · exact isClosed_Iic
      · exact isClosed_Ici
      · exact isClosed_univ
    rw [show {z : TorusCylinder | z ∈ t.domain ∧ |z.1| ≤ a.d} =
      (Icc (-a.d) a.d ∩ times t.side) ×ˢ univ from ?_]
    · exact (isCompact_Icc.inter_right h).prod isCompact_univ
    · rw [Tube.domain, Tube.span, span_side _ t.width_pos]
      ext z
      exact ⟨fun hz => ⟨⟨abs_le.mp hz.2, hz.1.1.2⟩, trivial⟩, fun hz =>
        ⟨⟨⟨abs_lt.mp ((abs_le.mpr hz.1.1).trans_lt a.narrow), hz.1.2⟩, trivial⟩,
         abs_le.mpr hz.1.1⟩⟩
  have : T2Space X := by cases domain X; assumption
  exact (dc.image_of_continuousOn (ht.smoothOn.continuousOn.mono (fun _ h => h.1))).isClosed

variable {m : ℕ} [HighOrder m] (hk : a.SupportedCutoff κ) (ht : t.Regular) (hV : V.Compatible t)
include hk ht hV

private theorem rep_op (y : Trace m E) :
    ∀ z ∈ t.domain, V.inTubeFrame t (a.op κ V m y) z =
      κ z.1 • (a.extL m y).eval (periodize z) :=
  fun _ hz => FramedBundle.inTubeFrame_insertModes ht hV (a.smooth hk) (a.tsub hk) (a.extL m y) hz

lemma trace_op (he : ∀ᶠ s in 𝓝 0, κ s = 1) (y : Trace m E) :
    V.boundaryTrace t m (a.op κ V m y) = y := by
  apply Modes.ext
  rw [FramedBundle.coef_boundaryTrace ht hV]
  exact a.jet0 he y (a.rep_op hk ht hV y)

lemma jet_op (he : ∀ᶠ s in 𝓝 0, κ s = 1) (y : Trace (m+1) E) :
    V.normalJet t (m+1) 1 (a.op κ V (m+1) y) = r • muDrop m y := by
  apply Modes.ext
  rw [FramedBundle.coef_normalJet ht hV (show 1 < m+1 by have := high_order m; omega)]
  exact a.jet1 he y (a.rep_op hk ht hV y)

private theorem rep_single (k : Fin 3 → ℤ) (v : E) :
    ∀ z ∈ t.domain, V.inTubeFrame t (a.op κ V m (Modes.single k v)) z = wave r κ k z • v :=
  fun z hz => (a.rep_op hk ht hV _ z hz).trans (a.eval_wave hk k v hz)

private theorem zero_off (y : Trace m E) {x : X} (hx : x ∉ a.strip) :
    a.op κ V m y x = 0 := by
  by_cases h : x ∈ t.range
  · obtain ⟨z, hz, rfl⟩ := h
    have h0 : κ z.1 = 0 := by
      by_contra hn
      exact hx ⟨z, ⟨hz, hk.bound _ (subset_tsupport _ hn)⟩, rfl⟩
    apply (V.frame z).symm.injective
    rw [map_zero]
    change V.inTubeFrame t _ z = _
    rw [a.rep_op hk ht hV y z hz, h0, zero_smul]
  · exact FramedBundle.insertModes_eq_zero ht hV (a.smooth hk) (a.tsub hk) (a.extL m y) h

variable (hW : W.Compatible t)
  {σ : Fin 4 → E →L[ℝ] F}
  {D : V.bundle.SobolevSections (m+1) →L[ℝ] W.bundle.SobolevSections m}
  (hD : Flat σ t V W D)
  (hf : ∀ u z, z ∈ t.domain → |z.1| ≤ a.d →
    W.inTubeFrame t (D u) z = flatD σ t.side (V.inTubeFrame t u) z)
include hW hD hf

private theorem eq_single (k : Fin 3 → ℤ) (v : E) :
    D (a.op κ V (m+1) (Modes.single k v)) =
      a.op κ W m (sym σ r m (Modes.single k v)) +
      a.op (deriv κ) W m (rem σ m (Modes.single k v)) := by
  apply HilbertSections.val_injective
  funext x
  change _ = a.op κ W m _ x + a.op (deriv κ) W m _ x
  by_cases hx : x ∈ a.strip
  · obtain ⟨z, ⟨hz, hd⟩, rfl⟩ := hx
    rw [sym_single, rem_single, map_add]
    change _ = a.op κ W m _ _ + a.op κ W m _ _ + _
    apply (W.frame z).symm.injective
    rw [map_add, map_add]
    change W.inTubeFrame t (D (a.op κ V _ _)) z =
      W.inTubeFrame t (a.op κ W m _) z + W.inTubeFrame t (a.op κ W m _) z +
      W.inTubeFrame t (a.op (deriv κ) W m _) z
    rw [hf _ _ hz hd, a.rep_single hk ht hW _ _ _ hz, a.rep_single hk ht hW _ _ _ hz,
      a.rep_single hk.der ht hW _ _ _ hz]
    exact flat_wave σ r (hk.smooth.differentiable (by simp)) k v
      (a.rep_single hk ht hV k v) hz
  · rw [a.zero_off hk ht hW _ hx, a.zero_off hk.der ht hW _ hx, add_zero]
    refine hD.isLocal _ _ ?_
    filter_upwards [(a.closed ht).isOpen_compl.mem_nhds hx] with _ hx
    exact a.zero_off hk ht hV _ hx

/-- Intertwining modulo compact operators. -/
lemma compact_error :
    IsCompactOperator
      (D.comp (a.op κ V (m+1)) - (a.op κ W m).comp (sym σ r m) :
        Trace (m+1) E →L[ℝ] W.bundle.SobolevSections m) := by
  have he : D.comp (a.op κ V (m+1)) =
      (a.op κ W m).comp (sym σ r m) + (a.op (deriv κ) W m).comp (rem σ m) :=
    ext_single (fun k v => a.eq_single hk ht hV hW hD hf k v)
  rw [he, add_sub_cancel_left]
  exact (compact_rem σ m).clm_comp (a.op (deriv κ) W m)

end Yamabe.Boundary.Poisson.ExtensionProfile

end

end

end OAI
