module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Averaging into the constants

For a continuous periodic function, the (positive) normalized Hecke orbit has
a constant in its compact-open closure, assuming suitable integrability and
density.

Compare `OAI/Computability/BorderVNP/Cover{HeckeCorrespondenceHaar,FrameConvergence}`
on stationarity and mixing for compact quotients. Similarly here one unfolds
to prove stationarity (we allow weighted fundamental domains and work with
symmetric correspondences). Our quotients are noncompact and our functions
need not be bounded. We construct a minimal element for a system of
nonincreasing lower semicontinuous quantities, which by stationarity has to
be constant. Compactness crucially uses **local sup norms**, not just L¹.

See `constant_in_closure`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Hecke


open Set Filter MeasureTheory
open scoped ENNReal Topology

universe u

variable {R : Type u} [Group R] {Γ : Subgroup R}

/-- Finite nonempty multiset of left cosets in R/Γ, Γ-stable, with chosen
representatives. -/
structure Correspondence (Γ : Subgroup R) where
  I : Type u
  [finite : Fintype I]
  [nonempty : Nonempty I]
  t : I → R
  stable (a : Γ) : ∃ e : Equiv.Perm I, ∀ i, ∃ b : Γ, (a : R) * t i = t (e i) * b

attribute [instance] Correspondence.finite Correspondence.nonempty

namespace Correspondence

def trivial (Γ : Subgroup R) : Correspondence Γ where
  I := PUnit
  t _ := 1
  stable a := ⟨Equiv.refl _, fun _ => ⟨a, by simp⟩⟩

def mul (C D : Correspondence Γ) : Correspondence Γ where
  I := C.I × D.I
  t i := C.t i.1 * D.t i.2
  stable a := by
    obtain ⟨e, he⟩ := C.stable a
    choose b hb using he
    choose d hd using fun i => D.stable (b i)
    refine ⟨e.prodShear d, fun (i, j) => ?_⟩
    obtain ⟨c, hc⟩ := hd i j
    exact ⟨c, by simp [Equiv.prodShear, ← mul_assoc, hb]; simp [mul_assoc, hc]⟩

def weight (C : Correspondence Γ) : ℝ := (Fintype.card C.I : ℝ)⁻¹

lemma weight_pos (C : Correspondence Γ) : 0 < C.weight := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

lemma weight_sum (C : Correspondence Γ) : ∑ _i : C.I, C.weight = 1 := by
  simp [weight, Fintype.card_ne_zero]

end Correspondence

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def Periodic (ρ : R →* G) (Γ : Subgroup R) {X : Type*} (f : G → X) : Prop :=
  ∀ x (a : Γ), f (x * ρ a) = f x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shift (f : C(G, E)) (x : G) : C(G, E) :=
  ⟨fun y => f (y * x), by fun_prop⟩

omit [NormedSpace ℝ E] in
lemma shift_left [LocallyCompactSpace G] (x : G) :
    Continuous (fun f : C(G, E) => shift f x) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    continuous_fst.eval (continuous_snd.mul continuous_const)

omit [NormedSpace ℝ E] in
lemma shift_right (f : C(G, E)) : Continuous (shift f) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    f.continuous.comp (continuous_snd.mul continuous_fst)

namespace Correspondence

def av (C : Correspondence Γ) (ρ : R →* G) (f : C(G, E)) : C(G, E) :=
  ∑ i, C.weight • shift f (ρ (C.t i))

lemma av_continuous [LocallyCompactSpace G] (C : Correspondence Γ) (ρ : R →* G) :
    Continuous (C.av ρ : C(G, E) → _) :=
  continuous_finsetSum _ fun _ _ => (shift_left _).const_smul C.weight

lemma av_apply (C : Correspondence Γ) (ρ : R →* G) (f : C(G, E)) (x : G) :
    C.av ρ f x = ∑ i, C.weight • f (x * ρ (C.t i)) := by
  rw [av, ContinuousMap.sum_apply]
  rfl

lemma av_trivial (ρ : R →* G) (f : C(G, E)) : (trivial Γ).av ρ f = f := by
  ext x; simp [av_apply, trivial, weight]

lemma av_mul (C D : Correspondence Γ) (ρ : R →* G) (f : C(G, E)) :
    (C.mul D).av ρ f = C.av ρ (D.av ρ f) := by
  have w : (C.mul D).weight = C.weight * D.weight := by
    change (Fintype.card (C.I × D.I) : ℝ)⁻¹ = _
    simp [weight, mul_comm]
  ext x
  simp only [av_apply, w, Finset.smul_sum, smul_smul]
  change (∑ i : C.I × D.I, (C.weight * D.weight) • f (x * ρ (C.t i.1 * D.t i.2))) = _
  simp [Fintype.sum_prod_type, mul_assoc]

lemma av_periodic (C : Correspondence Γ) {ρ : R →* G} {f : C(G, E)} (hf : Periodic ρ Γ f) :
    Periodic ρ Γ (C.av ρ f) := by
  intro x a
  obtain ⟨e, he⟩ := C.stable a
  rw [av_apply, av_apply]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  obtain ⟨b, hb⟩ := he i
  rw [mul_assoc, ← map_mul, hb, map_mul ρ, ← mul_assoc, hf]

end Correspondence

/-! ## Symmetric correspondences, stationarity -/

def HeckePair (Γ : Subgroup R) : Prop :=
  ∀ r : R, (range fun a : Γ => (((a : R) * r : R) : R ⧸ Γ)).Finite

def Correspondence.r (C : Correspondence Γ) (i : C.I × Γ) : R :=
  C.t i.1 * (i.2 : R)

def Correspondence.Symmetric (C : Correspondence Γ) : Prop :=
  ∃ e : Equiv.Perm (C.I × Γ), ∀ i, C.r (e i) = (C.r i)⁻¹

private lemma coset_eq {x y : R} (h : (x : R ⧸ Γ) = y) : ∃ a : Γ, y = x * a :=
  ⟨⟨_, QuotientGroup.eq.mp h⟩, by simp⟩

private lemma exists_symmetric_aux {S : Set (R ⧸ Γ)} (hs : S.Finite) (hne : S.Nonempty)
    (hi : ∀ x : R, (x : R ⧸ Γ) ∈ S → (↑(x⁻¹) : R ⧸ Γ) ∈ S) :
    ∃ C : Correspondence Γ, C.Symmetric ∧ ∀ x : R, (x : R ⧸ Γ) ∈ S → x ∈ range C.r := by
  let t (i : S) : R := i.val.out
  have ht i : (t i : R ⧸ Γ) = i := Quotient.out_eq _
  have hmul (x : R) (a : Γ) : ((x * a : R) : R ⧸ Γ) = x :=
    (QuotientGroup.eq.mpr (by simp)).symm
  have sm (a : Γ) : MapsTo (fun x => (a : R) • x) S S := by
    rintro ⟨x⟩ hx
    change (((a : R) * x : R) : R ⧸ Γ) ∈ S
    rw [show (a : R) * x = (x⁻¹ * ↑(a⁻¹) : R)⁻¹ by simp]
    apply hi
    rw [hmul]
    exact hi x hx
  let C : Correspondence Γ := {
    I := S
    t := t
    finite := hs.fintype
    nonempty := hne.to_subtype
    stable a := by
      let e : Equiv.Perm S := (MulAction.toPerm (a : R)).subtypeEquiv fun x =>
        ⟨fun h => sm a h, fun h => by
          change (a : R) • x ∈ S at h
          simpa using sm a⁻¹ h⟩
      refine ⟨e, fun i => coset_eq ?_⟩
      rw [ht]
      change (a : R) • i.val = (a : R) • (t i : R ⧸ Γ)
      rw [ht] }
  have pr (i : S) (a : Γ) : (C.r (i,a) : R ⧸ Γ) = i := (hmul _ _).trans (ht i)
  have sur (x : R) (hx : (x : R ⧸ Γ) ∈ S) : x ∈ range C.r := by
    obtain ⟨a,h⟩ := coset_eq (y := x) (ht ⟨_, hx⟩)
    exact ⟨(⟨_, hx⟩, a), h.symm⟩
  have inj : Function.Injective C.r := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have : i = j := Subtype.ext (by rw [← pr i a, h, pr])
    subst j
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  choose e he using fun i : C.I × Γ =>
    sur (C.r i)⁻¹ (hi _ (by rw [← Prod.eta i, pr]; exact i.1.2))
  have invol : Function.Involutive e := fun i => inj (by rw [he, he, inv_inv])
  exact ⟨C, ⟨invol.toPerm, he⟩, sur⟩

lemma exists_symmetric (hΓ : HeckePair Γ) (r : R) :
    ∃ C : Correspondence Γ, C.Symmetric ∧ 1 ∈ range C.r ∧ r ∈ range C.r := by
  let F : Set R := {1, r, r⁻¹}
  have hF : F.Finite := by simp [F]
  let S := ⋃ y ∈ F, range fun a : Γ => (((a : R) * y : R) : R ⧸ Γ)
  have sub (y : R) (hy : y ∈ F) : (y : R ⧸ Γ) ∈ S :=
    mem_biUnion hy ⟨1, by simp⟩
  have hi (x : R) (hx : (x : R ⧸ Γ) ∈ S) : (↑(x⁻¹) : R ⧸ Γ) ∈ S := by
    obtain ⟨y, hy, a, ha⟩ := mem_iUnion₂.mp hx
    obtain ⟨b, rfl⟩ := coset_eq ha
    have : y⁻¹ ∈ F := by
      simp only [F, mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with h | h | h <;> rw [h] <;> simp [F]
    exact mem_biUnion this ⟨b⁻¹, QuotientGroup.eq.mpr (by group; simp)⟩
  obtain ⟨C, h, sur⟩ := exists_symmetric_aux
    (hF.biUnion (fun y _ => hΓ y)) ⟨_, sub 1 (by simp [F])⟩ hi
  exact ⟨C, h, sur 1 (sub 1 (by simp [F])), sur r (sub r (by simp [F]))⟩

variable [MeasurableSpace G] [BorelSpace G]

structure Cutoff (ρ : R →* G) (Γ : Subgroup R) (w : G → ℝ≥0∞) : Prop where
  measurable : Measurable w
  sum (x : G) : ∑' a : Γ, w (x * ρ a) = 1

variable {ρ : R →* G} {w : G → ℝ≥0∞} (μ : Measure G)

private lemma unfold_sum [Countable Γ] (C : Correspondence Γ) (hw : Cutoff ρ Γ w)
    (F : G → G → ℝ≥0∞)
    (hper : ∀ x, Periodic ρ Γ (F x)) (hmeas : ∀ y, Measurable fun x => F x (x * y)) :
    ∫⁻ x, ∑ i, F x (x * ρ (C.t i)) ∂μ.withDensity w =
    ∑' i, ∫⁻ x, w x * w (x * ρ (C.r i)) * F x (x * ρ (C.r i)) ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul μ hw.measurable
      (Finset.measurable_fun_sum _ (fun _ _ => hmeas _)), ← lintegral_tsum]
  · congr 1
    funext x
    rw [Pi.mul_apply, Finset.mul_sum, ENNReal.tsum_prod', tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Correspondence.r, map_mul, ← mul_assoc, hper x (x * ρ (C.t i))]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hw.sum, mul_one]
  · exact fun _ => ((hw.measurable.mul <| hw.measurable.comp
      (measurable_mul_const _)).mul (hmeas _)).aemeasurable

def Stationary (ρ : R →* G) (Γ : Subgroup R) (ν : Measure G) : Prop :=
  ∀ (C : Correspondence Γ), C.Symmetric → ∀ (p : G → ℝ≥0∞),
  Periodic ρ Γ p → Measurable p →
  ∫⁻ x, ∑ i, ENNReal.ofReal C.weight * p (x * ρ (C.t i)) ∂ν = ∫⁻ x, p x ∂ν

lemma Cutoff.stationary [Countable Γ] [μ.IsMulRightInvariant] (hw : Cutoff ρ Γ w) :
    Stationary ρ Γ (μ.withDensity w) := by
  intro C hC p hp pm
  let q x := ENNReal.ofReal C.weight * p x
  have qm : Measurable q := measurable_const.mul pm
  have eq (x) : p x = ∑ _i : C.I, q x := by
    unfold q
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => C.weight_pos.le),
      C.weight_sum, ENNReal.ofReal_one, one_mul]
  conv => rhs; arg 2; ext x; rw [eq x]
  rw [unfold_sum μ C hw (fun _ y => q y)
        (fun _ x a => by simp [q, hp x a]) (fun _ => qm.comp (measurable_mul_const _)),
      unfold_sum μ C hw (fun x _ => q x) (fun _ _ _ => rfl) (fun _ => qm)]
  obtain ⟨e, he⟩ := hC
  conv => rhs; rw [← e.tsum_eq]
  refine tsum_congr fun i => ?_
  conv => rhs; rw [← lintegral_mul_right_eq_self _ (ρ (C.r i))]
  simp [he, mul_comm (w _) (w _)]

lemma Cutoff.ne_zero [Countable Γ] [μ.IsMulRightInvariant] (hw : Cutoff ρ Γ w)
    (h : μ ≠ 0) : μ.withDensity w ≠ 0 := by
  intro hn
  have hw0 : ∫⁻ x, w x ∂μ = 0 := by
    simpa [withDensity_apply] using DFunLike.congr_fun hn univ
  have hz : ∫⁻ x, ∑' a : Γ, w (x * ρ a) ∂μ = 0 := by
    rw [lintegral_tsum]
    · simp_rw [lintegral_mul_right_eq_self, hw0]
      simp
    · exact fun _ => (hw.measurable.comp (measurable_mul_const _)).aemeasurable
  simp [hw.sum, h] at hz

/-! ## A preorder defined by convex costs -/

structure Cost (X : Type*) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] where
  p : C(X, ℝ)
  nn x : 0 ≤ p x
  convex : ConvexOn ℝ univ p

namespace Cost

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [ProperSpace E]
variable (P : Cost C(G, E))

def value (f : C(G, E)) (x : G) : ℝ≥0∞ := ENNReal.ofReal (P.p (shift f x))

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [ProperSpace E] in
lemma continuous (f : C(G, E)) : Continuous (P.value f) :=
  ENNReal.continuous_ofReal.comp (P.p.continuous.comp (shift_right f))

end Cost

def profile (f : C(G, E)) (P : Cost C(G,E)) : ℝ≥0∞ := ∫⁻ x, P.value f x ∂μ

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [ProperSpace E]

omit [T2Space G] in
lemma profile_closed (p : Cost C(G,E) → ℝ≥0∞) : IsClosed {f | profile μ f ≤ p} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hg P
  refine le_trans ?_ (le_trans
    (lintegral_liminf_le (μ := μ) (u := atTop) fun n => (P.continuous (f n)).measurable) ?_)
  · refine lintegral_mono fun x => ?_
    have cont := (ENNReal.continuous_ofReal.comp P.p.continuous).comp (shift_left x)
    exact (cont.continuousAt.tendsto.comp hg).liminf_eq.ge
  · refine liminf_le_of_le (h := ?_)
    intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    exact hn.trans (hf n P)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [ProperSpace E] in
/-- Averaging decreases the cost. In case of equality (finite), Jensen
must hold with equality everywhere on the support. -/
private lemma Stationary.monotone (hs : Stationary ρ Γ μ) {C : Correspondence Γ}
    (hC : C.Symmetric) {f : C(G,E)} (hf : Periodic ρ Γ f) (P : Cost C(G,E)) :
    profile μ (C.av ρ f) P ≤ profile μ f P ∧
    (profile μ (C.av ρ f) P = profile μ f P → profile μ f P < ∞ →
     ∀ x ∈ μ.support, P.value (C.av ρ f) x =
       ∑ i, ENNReal.ofReal C.weight * P.value f (x * ρ (C.t i))) := by
  have hp : Periodic ρ Γ (P.value f) := by
    intro x a
    have : shift f (x * ρ a) = shift f x := by
      ext y; simpa [shift, ← mul_assoc] using hf (y*x) a
    rw [Cost.value, this]; rfl
  let rhs x := ∑ i, ENNReal.ofReal C.weight * P.value f (x * ρ (C.t i))
  have hc : Continuous rhs :=
    continuous_finsetSum _ fun _ _ =>
      (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
        ((P.continuous f).comp (continuous_id.mul continuous_const))
  have hj (x) : P.value (C.av ρ f) x ≤ rhs x := by
    rw [Cost.value, show shift (C.av ρ f) x =
          ∑ i, C.weight • shift f (x * ρ (C.t i)) from by
        ext y; simp [shift, C.av_apply, ContinuousMap.sum_apply, mul_assoc]]
    refine (ENNReal.ofReal_le_ofReal <| P.convex.map_sum_le
      (fun _ _ => C.weight_pos.le) C.weight_sum (fun _ _ => mem_univ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => smul_nonneg C.weight_pos.le (P.nn _))]
    simp [rhs, smul_eq_mul, ENNReal.ofReal_mul C.weight_pos.le, Cost.value]
  have hs' : ∫⁻ x, rhs x ∂μ = profile μ f P :=
    hs C hC _ hp (P.continuous f).measurable
  refine ⟨(lintegral_mono hj).trans_eq hs', fun he ht x hx => ?_⟩
  exact Measure.support_subset_of_isClosed (isClosed_eq (P.continuous (C.av ρ f)) hc)
    (ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall hj)
      (he.trans_lt ht).ne hc.measurable.aemeasurable (hs'.trans he.symm).le) hx

/-! ## Integrability and compactness -/

def Growth (f : C(G,E)) : Prop :=
  ∀ K : Set G, IsCompact K → (∫⁻ x, ⨆ y ∈ K, ‖f (y*x)‖ₑ ∂μ) < ∞

open scoped Pointwise
section
variable (B : Set G) [CompactSpace B]

private def oscillation (a : ℝ) (x y : G) (f : C(G, E)) : C(B,E) where
  toFun b := f (x * (b : G)⁻¹) - a • f (y * (b : G)⁻¹)
  continuous_toFun := by fun_prop

private def oscCost (a : ℝ) (x y : G) : Cost C(G,E) where
  p := ⟨fun f => ‖oscillation B a x y f‖, by
    apply Continuous.norm
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [oscillation, ContinuousMap.coe_mk]
    fun_prop⟩
  nn f := norm_nonneg (oscillation B a x y f)
  convex := by
    refine ⟨convex_univ, fun {f} _ {g} _ {c d} hc hd h => ?_⟩
    have aff : oscillation B a x y (c • f + d • g) =
          c • oscillation B a x y f + d • oscillation B a x y g := by
      ext
      simp [oscillation]
      module
    simp only [ContinuousMap.coe_mk, aff]
    exact (convexOn_norm convex_univ).2 (mem_univ _) (mem_univ _) hc hd h

omit [SecondCountableTopology G] [ProperSpace E] in
private lemma cost_lower (a : ℝ) (x y : G) (f : C(G,E)) :
    ‖f x - a • f y‖ₑ * μ B ≤ profile μ f (oscCost B a x y) := by
  rw [← setLIntegral_const]
  refine le_trans (setLIntegral_mono'
    (isCompact_iff_compactSpace.mpr (by infer_instance)).measurableSet ?_)
    (setLIntegral_le_lintegral B _)
  intro z hz
  simpa [oscCost, Cost.value, oscillation, shift, mul_assoc] using
    ENNReal.ofReal_le_ofReal <|
    (oscillation B a x y (shift f z)).norm_coe_le_norm ⟨z,hz⟩

variable [Nonempty B]

omit [BorelSpace G] [T2Space G] [SecondCountableTopology G] [ProperSpace E] in
private lemma cost_bound {f : C(G,E)} (hf : Growth μ f)
    (a : ℝ) (K : Set G) (hK : IsCompact K) :
    ∃ bound : G → ℝ≥0∞, (∫⁻ z, bound z ∂μ) < ∞ ∧
      ∀ x ∈ K, ∀ y ∈ K, ∀ z, (oscCost B a x y).value f z ≤ bound z := by
  let F z := ⨆ t ∈ K * B⁻¹, ‖f (t*z)‖ₑ
  refine ⟨fun z => (1 + ‖a‖ₑ) * F z, ?_, fun x hx y hy z => ?_⟩
  · rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_lt_top (by simp)
      (hf _ <| hK.mul (isCompact_iff_compactSpace.mpr (by infer_instance)).inv)
  · let g := oscillation B a x y (shift f z)
    obtain ⟨b,-,hb⟩ := isCompact_univ.exists_isMaxOn
      univ_nonempty g.continuous.norm.continuousOn
    have h : ‖g‖ ≤ ‖g b‖ := (g.norm_le (norm_nonneg _)).mpr fun _ => hb (mem_univ _)
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    simp only [ofReal_norm, add_mul, one_mul]
    have le (t) (ht : t ∈ K) : ‖f (t * (b : G)⁻¹ * z)‖ₑ ≤ F z :=
      le_iSup₂_of_le _ (mul_mem_mul ht (by simp)) le_rfl
    unfold g
    simp only [oscillation, shift, ContinuousMap.coe_mk]
    refine enorm_sub_le.trans ?_
    rw [enorm_smul]
    exact add_le_add (le x hx) (by gcongr; exact le y hy)

omit [T2Space G] [ProperSpace E] in
private lemma cost_tendsto {f : C(G,E)} (hf : Growth μ f) (x : G) :
    Tendsto (fun y => profile μ f (oscCost B 1 x y)) (𝓝 x) (𝓝 0) := by
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨b,hb,h⟩ := cost_bound μ B hf 1 K hK
  rw [← lintegral_zero (μ := μ)]
  refine tendsto_lintegral_filter_of_dominated_convergence b
    (Eventually.of_forall fun _ => (Cost.continuous _ _).measurable)
    (eventually_of_mem hx fun _ hy =>
      Eventually.of_forall (h _ (mem_of_mem_nhds hx) _ hy)) hb.ne
    (Eventually.of_forall fun z => ?_)
  have hc : Continuous fun y => oscillation B 1 x y (shift f z) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [oscillation, ContinuousMap.coe_mk]
    fun_prop
  have he : oscillation B 1 x x (shift f z) = 0 := by ext; simp [oscillation]
  simpa [Function.comp_def, he, Cost.value, oscCost] using (ENNReal.continuous_ofReal.comp hc.norm).tendsto x

end

variable [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
lemma profile_compact (hne : μ ≠ 0) {f : C(G,E)} (hf : Growth μ f) :
    IsCompact {g | profile μ g ≤ profile μ f} := by
  let S := {g | profile μ g ≤ profile μ f}
  obtain ⟨z,hz⟩ := Measure.nonempty_support hne
  obtain ⟨B,hB,hzB⟩ := exists_compact_mem_nhds z
  have pos := (Measure.mem_support_iff_forall _).mp hz _ hzB
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have : Nonempty B := ⟨z, mem_of_mem_nhds hzB⟩
  have he : Equicontinuous (fun g : S => ⇑g.val) := by
    refine fun x => Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    have hp : 0 < ENNReal.ofReal ε * μ B := by positivity
    filter_upwards [(cost_tendsto μ B hf x).eventually (gt_mem_nhds hp)] with y hy g
    have lt := ((cost_lower μ B 1 x y g.val).trans (g.2 _)).trans_lt hy
    rw [dist_eq_norm]
    by_contra! h
    exact lt.not_ge <| mul_le_mul_left (by
      simpa using ENNReal.ofReal_le_ofReal h) _
  rw [← (profile_closed μ (profile μ f)).closure_eq]
  have : T2Space (UniformOnFun G E {K | IsCompact K}) := by
    apply UniformOnFun.t2Space_of_covering
    exact eq_univ_of_forall fun y => ⟨{y}, isCompact_singleton, rfl⟩
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (𝔖 := {K | IsCompact K}) (F := fun g : C(G,E) => ⇑g) (fun _ h => h)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    (fun K _ => he.equicontinuousOn K) (fun _ _ x _ => ?_)
  obtain ⟨b,hb,h⟩ := cost_bound μ B hf 0 {x} isCompact_singleton
  let d := (∫⁻ z, b z ∂μ) / μ B
  have hd : d ≠ ∞ := (ENNReal.div_lt_top hb.ne pos.ne').ne
  refine ⟨_, isCompact_closedBall (0 : E) d.toReal, fun g hg => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have le : ‖g x‖ₑ ≤ d := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl pos.ne') (Or.inr hb.ne)).mpr
    simpa using ((cost_lower μ B 0 x x g).trans (hg _)).trans
      (lintegral_mono (h _ rfl _ rfl))
  simpa using ENNReal.toReal_mono hd le


private lemma minimal_in_compact {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [Preorder Y] (p : X → Y) (hc : ∀ y, IsClosed {x | p x ≤ y})
    (S : Set X) (hs : IsCompact S) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ z ∈ S, p z ≤ p x → p x ≤ p z := by
  let : Preorder S := Preorder.lift (fun x : S => OrderDual.toDual (p x))
  have : Nonempty S := hne.to_subtype
  have aux (c : Set S) (h : IsChain (· ≤ ·) c) (ne : c.Nonempty) : BddAbove c := by
    let t (i : c) := S ∩ {x | p x ≤ p i}
    have dir : Directed (· ⊇ ·) t := by
      intro i j
      rcases h.total i.2 j.2 with h | h
      · exact ⟨j, fun _ hx => ⟨hx.1, le_trans hx.2 h⟩, le_rfl⟩
      · exact ⟨i, le_rfl, fun _ hx => ⟨hx.1, le_trans hx.2 h⟩⟩
    have : Nonempty c := ne.to_subtype
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      t dir (fun i => ⟨i, i.val.2, le_rfl⟩)
      (fun _ => hs.inter_right (hc _)) (fun _ => hs.isClosed.inter (hc _))
    exact ⟨⟨x, (mem_iInter.mp hx this.some).1⟩, fun _ hi => (mem_iInter.mp hx ⟨_,hi⟩).2⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty aux
  exact ⟨m, m.2, fun z hz h => @hm ⟨z,hz⟩ h⟩

private def distCost (y : E) : Cost C(G,E) where
  p := ⟨fun f => dist (f 1) y, by fun_prop⟩
  nn _ := dist_nonneg
  convex := ⟨convex_univ, fun {f} _ {g} _ _ _ ha hb h =>
    (convexOn_dist y convex_univ).2 (mem_univ (f 1)) (mem_univ (g 1)) ha hb h⟩

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [ProperSpace E] in
private lemma distCost_value (y : E) (f : C(G,E)) (x) :
    (distCost y).value f x = edist (f x) y := by
  simp [Cost.value, distCost, shift, edist_dist]

omit [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [ProperSpace E] in
private lemma Growth.distCost_finite {f : C(G,E)} (hf : Growth μ f) (y) :
    profile μ f (distCost y) < ∞ := by
  have h : (∫⁻ x, ‖f x‖ₑ ∂μ) < ∞ := by simpa using hf {1} isCompact_singleton
  have h' : (∫⁻ x, ‖f x‖ₑ + ‖y‖ₑ ∂μ) < ∞ := by
    rw [lintegral_add_right _ measurable_const, lintegral_const]
    exact ENNReal.add_lt_top.mpr ⟨h, ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h'
  rw [distCost_value, edist_eq_enorm_sub]
  exact enorm_sub_le

/-- The closed Hecke orbit contains a constant.

* `R` a group with dense image in `G`, and `Γ ≤ R` a subgroup commensurated
  by it (`HeckePair`).
* `μ` is finite nonzero and stationary as for Haar restricted to a
  fundamental domain (or obtained via a cutoff, see `Cutoff.stationary`).
* `f` continuous, right-`Γ`-invariant, with integrable local sup norms.

Closure is in the compact-open topology.
-/
lemma constant_in_closure (dense : DenseRange ρ) (hp : HeckePair Γ)
    (hne : μ ≠ 0) (hs : Stationary ρ Γ μ)
    (f : C(G,E)) (hf : Periodic ρ Γ f) (hgrow : Growth μ f) :
    ∃ y, ContinuousMap.const G y ∈
      closure (range fun C : Correspondence Γ => C.av ρ f) := by
  let T := closure (range fun C : Correspondence Γ => C.av ρ f)
  have stable (C : Correspondence Γ) : MapsTo (C.av ρ) T T := by
    refine MapsTo.closure ?_ (C.av_continuous _)
    rintro _ ⟨D,rfl⟩
    exact ⟨_, C.av_mul D ρ f⟩
  obtain ⟨g, ⟨low, hg⟩, minimal⟩ := minimal_in_compact _ (profile_closed μ)
    ({g | profile μ g ≤ profile μ f} ∩ T)
    ((profile_compact μ hne hgrow).inter_right isClosed_closure)
    ⟨f, le_refl (profile μ f), subset_closure ⟨_, Correspondence.av_trivial _ _⟩⟩
  change profile μ g ≤ profile μ f at low
  have per : Periodic ρ Γ g := by
    intro x a
    refine closure_minimal (t := {g : C(G,E) | g (x*ρ a) = g x})
      ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hg
    · rintro _ ⟨C,rfl⟩
      exact C.av_periodic hf _ _
  obtain ⟨z,hz⟩ := Measure.nonempty_support hne
  have inv (r : R) : g (z * ρ r) = g z := by
    obtain ⟨C,hC,h1,hr⟩ := exists_symmetric hp r
    have step := hs.monotone μ hC per
    have dec : profile μ (C.av ρ g) ≤ profile μ g := fun P => (step P).1
    have rev := minimal _ ⟨dec.trans low, stable C hg⟩ dec
    -- Use the cost centered at exactly the barycenter at z!
    let y := C.av ρ g z
    have eq := (step (distCost y)).2 (le_antisymm (dec _) (rev _))
      ((low _).trans_lt (hgrow.distCost_finite μ y)) z hz
    simp only [distCost_value] at eq
    rw [show edist (C.av ρ g z) y = 0 from edist_self _] at eq
    have all (s : R) (hs : s ∈ range C.r) : g (z * ρ s) = y := by
      obtain ⟨⟨i,a⟩,rfl⟩ := hs
      simp only [Correspondence.r, map_mul, ← mul_assoc, per _ a]
      exact edist_eq_zero.mp ((mul_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => bot_le) |>.mp eq.symm i (Finset.mem_univ _))).resolve_left
          (ENNReal.ofReal_pos.mpr C.weight_pos).ne')
    simpa using (all _ hr).trans (all _ h1).symm
  have inv' : (fun x => g (z * x)) = fun _ => g z :=
    dense.equalizer (by fun_prop) continuous_const (funext inv)
  have : g = ContinuousMap.const G (g z) := by
    ext x
    simpa using congrFun inv' (z⁻¹ * x)
  exact ⟨g z, this ▸ hg⟩

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Hecke
