module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Port
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.PortBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Refract.RefractBounds
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.BudgetBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.SignalBasic
import OAI.NumberTheory.Langlands.Nose
import OAI.NumberTheory.Langlands.Param.EulerPart

/-!
# Marked finite-place cost on the character signal

Extract kernel trace under the conjugacy average. Inertia: on the
support subgroup, this has a fixed ratio to full trace (long string);
outside it, the whole signal vanishes. Lower bound conductor by this
support condition. Target degree: all transition values constant; obtain
one fixed palette expression times a positive hit probability.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open _root_.MeasureTheory

private lemma lc_weigh {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → Y} (hf : IsLocallyConstant f) (g : Y → ℝ) :
    (∫ x, g (f x) ∂μ) = ∑ y ∈ hf.range_finite.toFinset, μ.real {x | f x = y} * g y := by
  classical
  let s := hf.range_finite.toFinset
  let h y := {x | f x = y}.indicator (fun _ => g y)
  have he : (fun x => g (f x)) = fun x => ∑ y ∈ s, h y x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (f x)
      (hf.range_finite.mem_toFinset.mpr (Set.mem_range_self _))]
    · simp [h]
    · intro y _ hy; simp [h, hy.symm]
  have hm y : MeasurableSet {x | f x = y} := (hf {y}).measurableSet
  rw [he, integral_finsetSum s (fun y _ => (integrable_const _).indicator (hm y))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_indicator (hm y), setIntegral_const, smul_eq_mul]

private lemma lc_linear {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → Y → ℝ} (hf : IsLocallyConstant f) (A : (Y → ℝ) →ₗ[ℝ] ℝ) :
    A (fun y => ∫ x, f x y ∂μ) = ∫ x, A (f x) ∂μ := by
  have he : (fun y => ∫ x, f x y ∂μ) =
      ∑ g ∈ hf.range_finite.toFinset, μ.real {x | f x = g} • g := by
    funext y
    simpa [Finset.sum_apply] using lc_weigh μ hf (fun g => g y)
  rw [he, lc_weigh μ hf A, map_sum]
  simp

open WeilDegree LocalWeil HasTime Refract
open scoped ComplexConjugate

noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

private def mix (a : I → J → ℂ) (b : I ⊕ J → ℂ) : ℝ :=
  (∑ i, ∑ j, a i j * (b (.inl i) * conj (b (.inr j)))).re

private lemma mix_scale (c : ℝ) (a : I → J → ℂ) (b) :
    mix (fun i j => c * a i j) b = c * mix a b := by
  simp [mix, mul_assoc, ← Finset.mul_sum]

private lemma mix_zero (b : I ⊕ J → ℂ) : mix (fun _ _ => 0) b = 0 := by simp [mix]

private lemma nose_mix {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    (P : I ⊕ J → Param (W × SU2)) {n : ℕ}
    (hi : ∀ i, (P (.inl i)).dim ≤ n + 1)
    (hj : ∀ j, ∃ A : Param W, P (.inr j) = A.sp n)
    (w : W) (a : I → J → ℂ) (b : I ⊕ J → ℂ) :
    SU2.nose (time w) (fun x => mix a (fun k => (P k).char (w,x) / b k)) =
      SU2.ratio (time w) n * mix a (fun k => (P k).weilPart.char w / b k) := by
  let c (i j) := a i j / b (.inl i) / conj (b (.inr j))
  have row (f : I ⊕ J → ℂ) :
      mix a (fun k => f k / b k) = ∑ i, ∑ j, (c i j * f (.inl i) * conj (f (.inr j))).re := by
    simp_rw [mix, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_div₀]
    dsimp only [c]
    congr 1
    ring
  have e : (fun x => mix a (fun k => (P k).char (w,x) / b k)) =
      ∑ i, ∑ j, fun x =>
        (c i j * (P (.inl i)).char (w,x) * conj ((P (.inr j)).char (w,x))).re := by
    funext x
    simp only [Finset.sum_apply]; exact row _
  rw [e, row, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨A, he⟩ := hj j
  rw [he]
  exact Param.nose_tensor A (hi i) w _

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {q : Nat.Primes} (L : Port K q) (s : Split S q.val)

public lemma Port.lc_lift (P : Param (galMask K S)) :
    IsLocallyConstant (fun u => P.comp (L.lift s u)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  have hop : IsOpen {v | v * u⁻¹ ∈ galMask K S} :=
    (galMask K S).isOpen.preimage (continuous_id.mul continuous_const)
  filter_upwards [hop.mem_nhds (show u * u⁻¹ ∈ galMask K S by simp)] with v hv
  ext g
  let k : galMask K S := ⟨v * u⁻¹, hv⟩
  have e : L.lift s v g = k * L.lift s u g * k⁻¹ := by
    apply Subtype.ext
    change v * L.loc g * v⁻¹ = v * u⁻¹ * (u * L.loc g * u⁻¹) * (v * u⁻¹)⁻¹
    simp [mul_assoc]
  rw [Param.char_comp, Param.char_comp, e, P.char_mul_comm, inv_mul_cancel_left]

namespace ProbeData

open MeasureTheory.Langlands

variable (d : ProbeData ι S) (P : d.I ⊕ d.J → Param (galMask K S))
    (m : Modulation S)

private def tape (s : Split S q.val) (w : WP q) (u : K) (i : d.I) (j : d.J) : ℂ :=
  d.r m i j (s.loc (L.place u) (toGalois _ w))

private def stripe (s : Split S q.val) (w : WP q) (u : K) (x : SU2) : ℝ :=
  mix (tape L d m s w u) (fun k => ((P k).comp (L.lift s u)).char (w,x) / d.size k)
    / S.toSubgroup.index

private lemma lc_stripe (hd : d.Basic) (hm : m.Basic) (w) :
    IsLocallyConstant (stripe L d P m s w) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  have hc : Continuous (fun v => s.loc (L.place v) (toGalois _ w)) := by
    have h : Continuous (fun v : K => (w,v)) := continuous_const.prodMk continuous_id
    have := (L.continuous_gal s).comp h
    exact this
  filter_upwards [
    Filter.eventually_all.mpr (fun k => (L.lc_lift s (P k)).eventually_eq u),
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr fun j =>
      ((hd.lc_r hm i j).comp_continuous hc).eventually_eq u)
  ] with v h₁ h₂
  have e : tape L d m s w v = tape L d m s w u := funext fun i => funext fun j => h₂ i j
  change ∀ k, (P k).comp (L.lift s v) = (P k).comp (L.lift s u) at h₁
  funext x
  simp only [stripe, e, h₁]

variable [MeasurableSpace K] [BorelSpace K]

private lemma theta_stripe (w x) :
    d.theta P m (L.loc (w,x)) = ∫ u, stripe L d P m s w u x ∂haarProb K := by
  unfold theta
  congr 1; funext u
  change d.H P m (L.lift s u (w,x)) = _
  rw [H_coe, HMask, L.gal_lift]
  rfl

variable {L d P m} {t : Target S q} {z : d.I ⊕ d.J → ℂ}

private lemma Shape.read (hd : d.Basic) (hm : m.Basic) (h : d.Shape P L t z) (w : WP q) :
    kernel (d.theta P m ∘ L.loc) w =
      ∫ u, SU2.ratio (time w) (t.l-1) *
        (mix (tape L d m t.split w u) (d.full P L t.split u w) / S.toSubgroup.index)
        ∂haarProb K := by
  simp only [kernel, Function.comp_apply, theta_stripe L t.split]
  rw [lc_linear _ (lc_stripe L t.split d P m hd hm w)]
  congr 1
  funext u
  let Q k := (P k).comp (L.lift t.split u)
  have hi (i) : (Q (.inl i)).dim ≤ t.l-1+1 := by
    simpa [Q, Nat.sub_add_cancel t.l_pos] using h.short i
  have e := nose_mix Q hi (fun j => h.long j u) w (tape L d m t.split w u)
    (fun k => d.size k)
  let f x := mix (tape L d m t.split w u)
    (fun k => (Q k).char (w,x) / d.size k)
  have e' : stripe L d P m t.split w u = (S.toSubgroup.index : ℝ)⁻¹ • f := by
    funext x; rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]; rfl
  rw [e', map_smul, smul_eq_mul, mul_comm, ← div_eq_mul_inv, ← mul_div_assoc]
  exact congrArg (· / (S.toSubgroup.index : ℝ)) e

private lemma Shape.inertia (hd : d.Basic) (hm : m.Basic) (h : d.Shape P L t z)
    {w : WP q} (hw : w ∈ inertia (WP q)) :
    kernel (d.theta P m ∘ L.loc) w = (1 / t.l) * d.theta P m (L.loc (w,1)) := by
  rw [h.read hd hm, theta_stripe L t.split, ← integral_const_mul,
    time_eq, show deg w = 0 from hw, Int.cast_zero, zero_mul, SU2.ratio_zero_time,
    ← Nat.cast_add_one, Nat.sub_add_cancel t.l_pos]
  congr 1
  funext u
  have e : d.full P L t.split u w =
      fun k => ((P k).comp (L.lift t.split u)).char (w,1) / d.size k := by
    funext k; rw [full, Param.char_weilPart_on_inertia _ hw]
  rw [e]; rfl

private lemma erase {M : Mark S} (hm : m.Marked ℓ q M)
    {w : WP q} (hw : w ∈ inertia (WP q)) (hj : toGalois _ w ∉ M.J q) :
    d.theta P m (L.loc (w,1)) = 0 := by
  have e (u) : tape L d m hm.split w u = fun _ _ => 0 := by
    funext i j
    exact d.r_eq_zero (fun a ha => by_contra fun hb =>
      hj (hm.inertia (L.place u) ((LocalWeil.mem_inertia _).mp hw) ⟨ha, hb⟩)) i j
  rw [theta_stripe L hm.split]
  simp_rw [stripe, e, mix_zero, zero_div]
  exact integral_zero _ _

open UpperRam in
private lemma rent_le (M : Mark S) (F : WP q × SU2 → ℝ) (h : Visible F)
    (he : ∀ u : inertia (WP q), toGalois _ u ∉ M.J q → F (u.val, 1) = 0)
    (hk : ∀ u : inertia (WP q), kernel F u = (1 / M.l) * F (u.val, 1)) :
    F 1 * M.rent q ≤ cond F := by
  let J := (M.J q).comap (toGalois _).toMonoidHom
  have hj : IsOpen (J.subgroupOf (inertia (WP q)) : Set (inertia (WP q))) :=
    (M.J_open q).preimage (((toGalois _).continuous.comp continuous_subtype_val).subtype_mk
      (fun u => (LocalWeil.mem_inertia _).mp u.prop))
  have hf (r : ℝ) : M.upperFraction q r = (J.relIndex (ram r) : ℝ)⁻¹ := by
    rw [Mark.upperFraction, ← map_ram, ← Subgroup.relIndex_comap]
  rw [Mark.rent_eq, Refract.cond, mul_add]
  apply add_le_add
  · rw [← M.upperFraction_of_nonpos q le_rfl, hf, ram_zero, mul_sub, mul_one,
      sub_le_sub_iff_left]
    apply (h.beta_zero_le J hj he (by positivity) hk).trans
    exact le_of_eq (by ring)
  · rw [← integral_const_mul]
    refine integral_mono ((M.integrable_exterior q _).const_mul _) h.integrable (fun r => ?_)
    rw [hf]
    exact h.le_defect J hj he r

public lemma Shape.rent (hd : d.Basic) (hm : m.Basic) (h : d.Shape P L t z)
    (ht : m.Marked ℓ q t.mark) (hv : Visible (d.theta P m ∘ L.loc)) :
    d.theta P m 1 * t.mark.rent q ≤ Refract.cond (d.theta P m ∘ L.loc) := by
  simpa only [Function.comp_apply, map_one] using rent_le t.mark _ hv
    (fun u => erase ht u.prop) (fun u => h.inertia hd hm u.prop)

public lemma Shape.miss (hd : d.Basic) (hm : m.Basic) (h : d.Shape P L t z)
    (ht : m.Marked ℓ q t.mark)
    {j : ℕ} (hj : 0 < j) (hne : j ≠ t.n) (hr : delay q j ≤ m.D) :
    beta (d.theta P m ∘ L.loc) j = 0 := by
  have e (i) (u) : tape L d m t.split (scan j i) u = fun _ _ => 0 := by
    have hp : m.Positive q (toGalois _ (scan j i)) j := ⟨Deg.of_deg (deg_scan _ _), hj, hr⟩
    funext r s
    exact d.r_eq_zero (fun a ha => by_contra fun hb =>
      hne (ht.jump (L.place u) hp ⟨ha, hb⟩).1) r s
  simp_rw [beta, h.read hd hm, e, mix_zero, zero_div, mul_zero, integral_zero]

public lemma Shape.burst (hd : d.Basic) (hm : m.Basic) (h : d.Shape P L t z)
    {ε} (ht : d.Targeted t ε m) :
    beta (d.theta P m ∘ L.loc) t.n =
      (m.mass / S.toSubgroup.index) * (glint ε * L.gain t * d.flash t z) := by
  have e i u :
      mix (tape L d m t.split (scan t.n i) u) (d.full P L t.split u (scan t.n i)) =
        m.mass * glint ε * d.flash t z * L.event t (scan t.n i) u := by
    have hw := deg_scan t.n i
    have he := ht.hit (L.place u) (Deg.of_deg hw)
    by_cases hg : t.Hit (t.split.loc (L.place u) (toGalois _ (scan t.n i)))
    · have : tape L d m t.split (scan t.n i) u =
          fun r s => ((m.mass * glint ε : ℝ) : ℂ) * d.spark t r s := by
        funext r s; rw [tape, he, ite_eq_left hg, Complex.ofReal_mul]
      rw [h.hit u _ hw hg, this, mix_scale, Port.event, ite_eq_left hg, mul_one]; rfl
    · have : tape L d m t.split (scan t.n i) u = fun _ _ => 0 := by
        funext r s; rw [tape, he, ite_eq_right hg]
      rw [this, mix_zero, Port.event, ite_eq_right hg, mul_zero]
  simp_rw [beta, h.read hd hm, e, time_of_deg (deg_scan t.n _), integral_const_mul,
    integral_div, integral_const_mul,
    Port.gain, Port.chance]
  ring

end ProbeData
end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
