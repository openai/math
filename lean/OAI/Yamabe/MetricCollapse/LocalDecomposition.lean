module

public import OAI.Yamabe.MetricCollapse.VerticalCoordinates
public import OAI.Yamabe.MetricCollapse.CometricAlgebra
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative

/-!
Local cometric decompositions are preserved by sums, rescaling and products.
-/

namespace OAI

set_option maxSynthPendingDepth 8

public section

namespace Yamabe.MetricCollapse

open Manifolds Filter Topology
open scoped Yamabe.NormedInstances

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Submodule ℝ E} {W : Submodule ℝ F} {x : E}
  {p q : Prop} {s : FamilyField E}

namespace LocalDecomposition

lemma mono (h : LocalDecomposition V s x p) (hp : q → p) : LocalDecomposition V s x q :=
  h.transfer .rfl hp

lemma congr {r : FamilyField E} (h : LocalDecomposition V s x p) (he : r =ᶠ[𝓝 x] s) :
    LocalDecomposition V r x p :=
  h.transfer he id

lemma constantAlong (h : LocalDecomposition V s x p) : ConstantAlong V s x := by
  induction h with
  | backgroundTerm _ _ fq fd => exact fq.op fd CometricFamily.backgroundTerm
  | exponentialTerm _ _ _ fa fb => exact fa.op fb (CometricFamily.exponentialTerm _)
  | add _ _ ih ih' => exact ih.op ih' (· + ·)
  | transfer _ he _ ih => exact ih.congr he

lemma eventually (h : LocalDecomposition V s x p) : ∀ᶠ y in 𝓝 x, LocalDecomposition V s y p := by
  induction h with
  | backgroundTerm sq sd fq fd pq pd =>
    filter_upwards [sq.eventually, sd.eventually, fq.eventually, fd.eventually,
      pq.eventually_nhds, pd.eventually_nhds] using fun _ => .backgroundTerm
  | @exponentialTerm x v _ b p hv sa sb fa fb pa pb hot =>
    have h : ∀ᶠ y in 𝓝 x, p → v ≠ 0 ∧ 0 < b y := by
      rw [eventually_imp_distrib_left]
      exact fun hp => (Eventually.of_forall fun _ => (hot hp).1).and
        (sb.continuousAt.eventually (lt_mem_nhds (hot hp).2))
    filter_upwards [sa.eventually, sb.eventually, fa.eventually, fb.eventually,
      sa.continuousAt.eventually (lt_mem_nhds pa), pb.eventually_nhds, h]
      using fun _ => .exponentialTerm hv
  | add _ _ ih ih' => filter_upwards [ih, ih'] using fun _ => .add
  | transfer _ he hp ih =>
    filter_upwards [ih, he.eventually_nhds] using fun _ h e => h.transfer e hp

lemma positiveSemidefinite (h : LocalDecomposition V s x p) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (s x N t).PositiveSemidefinite := by
  induction h with
  | backgroundTerm _ _ _ _ pq => exact pq.self_of_nhds.smul (div_nonneg ht (sq_nonneg _))
  | exponentialTerm _ _ _ _ _ pa pb =>
    apply (Cometric.PositiveSemidefinite.rankOne _).smul
    refine mul_nonneg (sub_nonneg.mpr <| Real.one_le_exp ?_) pa.le
    exact mul_nonneg (by positivity) pb.self_of_nhds
  | add _ _ ih ih' => exact ih.add ih'
  | transfer _ he _ ih => rwa [he.eq_of_nhds]

lemma smoothAt (h : LocalDecomposition V s x p) (N : ℕ) (t : ℝ) :
    SmoothAt ⊤ (fun y => s y N t) x := by
  induction h with
  | backgroundTerm sq sd _ _ _ pd =>
    refine (smoothAt_const.div ((smoothAt_const.add (smoothAt_const.mul sd)).pow 2) ?_).smul sq
    have := pd.self_of_nhds
    positivity
  | exponentialTerm _ sa sb =>
    exact ((((SmoothAt.of_contDiff Real.contDiff_exp).comp (smoothAt_const.mul sb)).sub smoothAt_const).mul sa).smul
      smoothAt_const
  | add _ _ ih ih' => exact ih.add ih'
  | transfer _ he _ ih =>
    exact ih.congr_of_eventuallyEq (he.mono fun _ e => congrArg (fun r => r N t) e)

lemma initial_scaling (h : LocalDecomposition V s x p) (t : ℝ) :
    s x 0 t = t • s x 0 1 := by
  induction h with
  | backgroundTerm => simp [CometricFamily.backgroundTerm]
  | exponentialTerm => simp [CometricFamily.exponentialTerm]
  | add _ _ ih ih' => simp only [Pi.add_apply, smul_add]; exact congrArg₂ (· + ·) ih ih'
  | transfer _ he _ ih => rwa [he.eq_of_nhds]

lemma eval_zero (h : LocalDecomposition V s x p) (N : ℕ) :
    s x N 0 = 0 := by
  induction h with
  | backgroundTerm => simp [CometricFamily.backgroundTerm]
  | exponentialTerm => simp [CometricFamily.exponentialTerm]
  | add _ _ ih ih' => simp [ih, ih']
  | transfer _ he _ ih => rwa [he.eq_of_nhds]

lemma rescale_zero (h : LocalDecomposition V s x p) : (s x).rescale 0 = 0 := by
  funext N t
  simp [CometricFamily.rescale, h.eval_zero]

/-! ## Freezing and rescaling

Rescaling multiplies the coefficient of each background term and the exponent of each
exponential term. The local decomposition extends through zero scaling. -/

/-- A background term without stretching varies linearly with the rescaling parameter. -/
lemma background {a : E → Cometric E} (sa : SmoothAt ⊤ a x) (fa : ConstantAlong V a x)
    (pa : ∀ᶠ y in 𝓝 x, (a y).PositiveSemidefinite) :
    LocalDecomposition V (fun y _ t => t • a y) x False := by
  refine (backgroundTerm (d := fun _ => 0) sa smoothAt_const fa .const pa
    (Eventually.of_forall fun _ => le_rfl)).congr ?_
  refine Eventually.of_forall fun _ => ?_
  funext N t
  simp [CometricFamily.backgroundTerm]

lemma zero : LocalDecomposition V 0 x False := by
  refine (background (a := fun _ => 0) smoothAt_const .const
    (Eventually.of_forall fun _ => Cometric.PositiveSemidefinite.zero)).congr ?_
  refine Eventually.of_forall fun _ => ?_
  funext N t
  simp

lemma freeze {V' : Submodule ℝ E} (h : LocalDecomposition V s x p) (hV : V' ≤ V) :
    LocalDecomposition V' s.freeze x False := by
  refine (background (h.smoothAt 0 1)
    ((h.constantAlong.postcomp fun r => r 0 1).mono hV)
    (h.eventually.mono fun _ hy => hy.positiveSemidefinite 0 zero_le_one)).congr ?_
  filter_upwards [h.eventually] with y hy
  funext N t
  exact hy.initial_scaling _

lemma rescale {c : E → ℝ} (h : LocalDecomposition V s x p) (sc : SmoothAt ⊤ c x)
    (fc : ConstantAlong V c x)
    (pc : ∀ᶠ y in 𝓝 x, 0 ≤ c y) :
    LocalDecomposition V (s.rescale c) x (p ∧ 0 < c x) := by
  induction h with
  | backgroundTerm sq sd fq fd pq pd =>
    refine (backgroundTerm (sc.smul sq) sd (fc.op fq (· • ·)) fd
      ((pq.and pc).mono fun _ h => h.1.smul h.2) pd).transfer ?_ And.left
    exact Eventually.of_forall fun _ => CometricFamily.rescale_backgroundTerm ..
  | exponentialTerm hv sa sb fa fb pa pb hot =>
    refine (exponentialTerm hv sa (sc.mul sb) fa (fc.op fb (· * ·)) pa
      ((pc.and pb).mono fun _ h => mul_nonneg h.1 h.2)
      (fun hp => ⟨(hot hp.1).1, mul_pos hp.2 (hot hp.1).2⟩)).congr ?_
    exact Eventually.of_forall fun _ => CometricFamily.rescale_exponentialTerm ..
  | add _ _ ih ih' =>
    exact ((ih sc fc pc).add (ih' sc fc pc)).mono or_and_right.mp
  | transfer _ he hp ih =>
    exact (ih sc fc pc).transfer
      (he.mono fun y h => congrArg (CometricFamily.rescale (c y)) h)
      (fun h => ⟨hp h.1, h.2⟩)

end LocalDecomposition

namespace InitiallyPositive

lemma rescale {a : ℝ} (h : InitiallyPositive (s x)) (ht : LocalDecomposition V s x p) (ha : 0 < a) :
    InitiallyPositive ((s x).rescale a) := by
  unfold InitiallyPositive CometricFamily.rescale
  rw [one_mul, ht.initial_scaling]
  exact h.pos_zero.smul ha

lemma add_localDecomposition {r : CometricFamily E} (h : InitiallyPositive r)
    (ht : LocalDecomposition V s x p) :
    InitiallyPositive (r + s x) :=
  h.add_nonneg (ht.positiveSemidefinite 0 zero_le_one)

lemma localDecomposition_add {r : CometricFamily E} (h : InitiallyPositive r)
    (ht : LocalDecomposition V s x p) :
    InitiallyPositive (s x + r) :=
  h.nonneg_add (ht.positiveSemidefinite 0 zero_le_one)

end InitiallyPositive

/-! ## Transport -/

/-- Smooth differential on normed spaces, via a dummy argument. -/
lemma smoothAt_fderiv {f : E → F} (h : SmoothAt ⊤ f x) : SmoothAt ⊤ (fderiv ℝ f) x := by
  have hf : SmoothAt ⊤ (fun z : E × E => f z.2) (x, x) := h.comp smoothAt_snd
  exact (hf.fderiv_right (m := ⊤) le_top).comp_of_eq (smoothAt_id.prodMk smoothAt_id) rfl

namespace LocalDecomposition

private lemma transport {s : FamilyField F} {f : E → F}
    (h : LocalDecomposition W s (f x) p) (L : E → (F →L[ℝ] E))
    (sf : SmoothAt ⊤ f x)
    (mf : ∀ᶠ z : E × E in 𝓝 (x, x), z.2 - z.1 ∈ V → f z.2 - f z.1 ∈ W)
    (sL : SmoothAt ⊤ L x)
    (fL : ConstantAlong V L x)
    (iL : Function.Injective (L x))
    (mL : ∀ v ∈ W, L x v ∈ V)
    (kL : ∀ᶠ y in 𝓝 x, ∀ v ∈ W, L y v = L x v) :
    LocalDecomposition V (fun y => (s (f y)).push (L y)) x p := by
  generalize e : f x = z at h
  induction h with
  | backgroundTerm sq sd fq fd pq pd =>
    cases e
    refine (backgroundTerm
      ((SmoothAt.of_contDiff Cometric.contDiff_push).comp (sL.prodMk (sq.comp sf))) (sd.comp sf)
      (fL.op (fq.comp' sf.continuousAt mf) Cometric.push) (fd.comp' sf.continuousAt mf)
      ((sf.continuousAt.eventually pq).mono fun _ h => h.push _)
      (sf.continuousAt.eventually pd)).congr ?_
    exact Eventually.of_forall fun _ => CometricFamily.push_backgroundTerm ..
  | exponentialTerm hv sa sb fa fb pa pb hot =>
    cases e
    refine (exponentialTerm (mL _ hv) (sa.comp sf) (sb.comp sf)
      (fa.comp' sf.continuousAt mf) (fb.comp' sf.continuousAt mf)
      pa (sf.continuousAt.eventually pb)
      (fun hp => ⟨(map_ne_zero_iff _ iL).mpr (hot hp).1, (hot hp).2⟩)).congr ?_
    filter_upwards [kL] with _ hy
    rw [CometricFamily.push_exponentialTerm, hy _ hv]; rfl
  | add _ _ ih ih' =>
    exact ((ih e).add (ih' e)).congr (Eventually.of_forall fun _ => CometricFamily.push_add ..)
  | transfer _ he hp ih =>
    cases e
    exact (ih rfl).transfer
      ((sf.continuousAt.eventually he).mono fun y hy => congrArg (CometricFamily.push (L y)) hy) hp

lemma cross {r : FamilyField F} {y : F} (h : LocalDecomposition V s x p)
    (h' : LocalDecomposition W r y q) :
    LocalDecomposition (V.prod W) (s.cross r) (x, y) (p ∨ q) := by
  refine add (transport (f := Prod.fst) h (fun _ => .inl ℝ E F) smoothAt_fst
    (Eventually.of_forall fun _ h => h.1) smoothAt_const .const
    (fun _ _ e => congrArg Prod.fst e) (fun _ m => ⟨m, W.zero_mem⟩)
    (Eventually.of_forall fun _ _ _ => rfl)) ?_
  exact transport (f := Prod.snd) h' (fun _ => .inr ℝ E F) smoothAt_snd
    (Eventually.of_forall fun _ h => h.2) smoothAt_const .const
    (fun _ _ e => congrArg Prod.snd e) (fun _ m => ⟨V.zero_mem, m⟩)
    (Eventually.of_forall fun _ _ _ => rfl)

lemma pull {s : FamilyField F} {f : E → F} (h : LocalDecomposition W s (f x) p)
    (hf : VerticalChange V W f x) :
    LocalDecomposition V (s.pull f) x p := by
  refine transport h (fun y => (diff f y).inverse) hf.localDiffeomorphismAt.smoothAt hf.maps ?_
    (hf.constantAlong_diff.postcomp (·.inverse)) hf.diff_invertible.inverse.injective
    (fun _ => hf.inverse_mem) hf.stable_inverse
  obtain ⟨g, hg⟩ := hf.localDiffeomorphismAt
  have hs : SmoothAt ⊤ (diff g) (f x) := by
    rw [show diff g = fderiv ℝ g from funext (diff_selfModel _)]
    exact smoothAt_fderiv hg.inv_smoothAt
  refine (hs.comp hg.smoothAt).congr_of_eventuallyEq ?_
  filter_upwards [hg.eventually] with _ hy
  exact ContinuousLinearMap.inverse_equiv (hy.of_le le_top).diffEquiv

end LocalDecomposition

end Yamabe.MetricCollapse

end

end OAI
