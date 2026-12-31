module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Cellular
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Drift
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mode.Echo
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corr
import OAI.NumberTheory.Langlands.FourierUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PurePoint

/-!
# Projection onto the slot; sides of energy sampled formula
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands MeasureTheory.Langlands

open ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


/-- The signal projected to the mode at every time. -/
def component (i : Mode L) (F : TimeGroup L.G → ℂ) : TimeGroup L.G → ℂ :=
  fun z => i.proj (fun a => F (z.1,a)) z.2

structure Pane (f : L.G → ℂ) : Prop where
  signal : IsSignal f
  reads {x y} : L.label x = L.label y → f x = f y

variable {i : Mode L} {f g : L.G → ℂ}

section
open Reading Score

private lemma pane (f : Frame L) : Pane f := ⟨f.signal, fun h => f.same (L.label_eq.mp h)⟩

private lemma Pane.as_frame (hf : Pane f) : ∃ g : Frame L, ⇑g = f :=
  ⟨Reading.mk _ hf.signal (fun _ _ h => hf.reads (Subtype.ext h)),rfl⟩

lemma Mode.Slot.pane (h : i.Slot f) : Pane f := by
  obtain ⟨g,_,rfl⟩ := i.slot_ex h
  exact Cel.pane g

lemma Pane.sq (hf : Pane f) : Integrable (fun x => ‖f x‖^2) (haarProb L.G) := by
  obtain ⟨g,rfl⟩ := hf.as_frame
  exact g.int_sq

lemma Pane.dot (hf : Pane f) (hg : Pane g) :
    Integrable (fun x => conj (f x) * g x) (haarProb L.G) := by
  obtain ⟨u,rfl⟩ := hf.as_frame
  obtain ⟨v,rfl⟩ := hg.as_frame
  exact u.int_dot v

lemma Pane.fusable (hf : Pane f) (hg : Pane g) (x) :
    Integrable (fun y => f y * g (y⁻¹ * x)) (haarProb L.G) :=
  hf.signal.integrable_mulConv hg.signal x

lemma Mode.Slot.closed (hf : i.Slot f) (hg : i.Slot g) : i.Slot (fuse f g) := by
  obtain ⟨u,hu,rfl⟩ := i.slot_ex hf
  obtain ⟨v,_,rfl⟩ := i.slot_ex hg
  exact (i.slot_iff (u*v)).mpr (by rw [i.facet_left,hu])

lemma Mode.slot_unit (i : Mode L) : i.Slot i.unit := by
  rw [← i.coe_e, i.slot_iff,i.facet_e]

lemma Mode.projection (i : Mode L) (hf : Pane f) :
    i.Slot (i.proj f) ∧ ∀ g, i.Slot g → dot g (i.proj f) = dot g f := by
  obtain ⟨u,rfl⟩ := hf.as_frame
  rw [← i.coe_facet u]
  refine ⟨i.slot_facet u, fun g hg => ?_⟩
  obtain ⟨v,hv,rfl⟩ := i.slot_ex hg
  change ⟪v,i.facet u⟫_ℂ = ⟪v,u⟫_ℂ
  rw [i.adjoint,hv]

lemma Pane.pair {μ : Pair L} [IsFiniteMeasure μ] (hf : Pane f) (hg : Pane g) :
    Integrable (fun p => conj (f p.1) * g p.2) μ := by
  obtain ⟨u,rfl⟩ := hf.as_frame
  obtain ⟨v,rfl⟩ := hg.as_frame
  exact (u.both_signal v).integrable

lemma Mode.multiplier {μ : Pair L} (h : Coupled μ) (hf : Pane f) (hg : i.Slot g) :
    (∫ p, conj (f p.1) * g p.2 ∂drift μ) = i.coeff μ * dot f g := by
  obtain ⟨u,rfl⟩ := hf.as_frame
  obtain ⟨v,hv,rfl⟩ := i.slot_ex hg
  exact echo u v h i hv

variable {F : TimeGroup L.G → ℂ}

private lemma as_score (hf : IsSignal F) (lf : Reads L.label F) : ∃ g : Score L, ⇑g = F := by
  refine ⟨Reading.mk _ hf ?_,rfl⟩
  rintro ⟨x,a⟩ ⟨y,b⟩ ⟨rfl : x=y,h⟩
  exact lf _ _ _ (Subtype.ext h)

lemma hat_side (hf : IsSignal F) (t : ℝ) (a : L.G) :
    LaplaceIntegrable (fun x => F (ofAdd x,a)) (Complex.I * t) := by
  have h : IsSignal (fun x : ℝ => F (ofAdd x,a)) := line hf measurable_const
  exact (h.continuous_mul (by fun_prop)).integrable

lemma tiles_meaning (hf : IsSignal F) (lf : Reads L.label F) (i : Mode L) :
    (∀ x, Pane (fun a => F (x,a))) ∧ (∀ t, Pane (hat F t)) ∧
    IsSignal (component i F) ∧
    (∀ t, i.Slot (tiles F (i,t)) ∧ tiles F (i,t) = hat (component i F) t) ∧
    Continuous (fun t => sq (tiles F (i,t))) := by
  obtain ⟨G,rfl⟩ := as_score hf lf
  have hc : component i G = i.cut G := by
    funext (x,a)
    change i.proj (slice x G) a = slice x (i.cut G) a
    rw [i.slice_cut,i.coe_facet]
  rw [hc]
  unfold tiles
  simp_rw [← hatAt_coe]
  refine ⟨fun x => pane (slice x G),fun _ => pane _, (i.cut G).signal, ?_, ?_⟩
  · intro t
    rw [i.hat_cut]
    exact ⟨(i.projection (pane _)).1,(i.coe_facet _).symm⟩
  · simp only [← i.coe_facet,Frame.sq_eq]
    exact ((i.continuous_facet_map.comp (continuous_hatAt G)).norm).pow 2

end

/-- For `tiles_meaning` on genuine real signals. -/
lemma tint_side (F : TimeGroup L.G → ℝ) (hf : IsSignal F) (lf : Reads L.label F) :
    IsSignal (tint F) ∧ Reads L.label (tint F) :=
  ⟨hf.map Complex.continuous_ofReal rfl,
    fun _ _ _ e => congrArg Complex.ofReal (lf _ _ _ e)⟩

namespace Release

variable {E : (TimeGroup L.G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes}
  {Λ : Quarters → Measure (L.G × L.G)}
  {M : Mode L → Measure ℝ} {R : Mode L → ℝ → ℝ}

theorem charge_integral (h : Release E S Λ M R) (Y : Tiles L) :
    charge (cmass M) Y = (ENNReal.ofReal (4*π))⁻¹ *
      ∑' i, ∫⁻ t, ENNReal.ofReal (sq (Y (i,t))) ∂M i := by
  unfold charge
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  apply tsum_congr; intro i
  have hp : PurePoint (M i) := by
    refine ⟨(M i).support, ?_, Measure.measure_compl_support⟩
    rw [← univ_inter (M i).support, ← iUnion_compactCovering ℝ,iUnion_inter]
    exact countable_iUnion fun n => ((h.pair i).discrete _ (isCompact_compactCovering ℝ n)).countable
  have := (h.pair i).growth.isLocallyFiniteMeasure
  rw [hp.lintegral, ← ENNReal.tsum_mul_left]
  apply tsum_congr; intro t
  unfold cmass
  dsimp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    measureReal_def, ENNReal.ofReal_toReal (isCompact_singleton.measure_lt_top.ne),
    div_eq_mul_inv]
  ac_rfl

end Release

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
