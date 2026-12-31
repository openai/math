module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.AngleDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Kit
public import OAI.NumberTheory.Langlands.RadialEnd
public import OAI.NumberTheory.Langlands.UltraLimit.UltraTitsBridge
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Computing physical derivatives via pointed metric ultralimits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open _root_.Filter MeasureTheory GaloisReciprocity GaloisReciprocity.Gr
open scoped Topology

section Iter

variable {I : Type} {U : UFrame I} {f : ℝ → I → ℝ} {r : ℝ}

theorem RightLimit.of {g : ℝ → ℝ} (hi : ∀ t, Tendsto (f t) U.f (𝓝 (g t)))
    (ho : Tendsto g (𝓝[>] 0) (𝓝 r)) : RightLimit U f r := by
  refine ⟨fun t => ?_, ho.congr fun t => (hi t).limUnder_eq.symm⟩
  rw [(hi t).limUnder_eq]
  exact hi t

theorem RightLimit.eventually (h : RightLimit U f r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ i in U.f, |f t i - r| < ε := by
  have hmr : r ∈ {x | |x - r| < ε} := by simpa
  have ho : IsOpen {x | |x - r| < ε} := isOpen_lt (by fun_prop) continuous_const
  exact (h.outer.eventually (ho.mem_nhds hmr)).mono fun t ht =>
    (h.inner t).eventually (ho.mem_nhds ht)

end Iter

variable {I : Type} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CutOK (L i)] {U : UFrame I}
  {Y D E : ∀ i, Score2 (L i)}

private theorem Tame.bound (h : Tame U D) : UltraBound U.ultra 1 0 D := by
  simpa [UltraBound, Tame] using h

theorem Tame.tendsto (h : Tame U D) : Tendsto (fun i => dist (D i) 0) U.f (𝓝 (speed U D)) :=
  tendsto_nhds_limUnder (by simpa using h.bound.exists_tendsto)

open UltraLimit

/-- Recover the physical tangent derivatives from direction representatives in the
pointed space. -/
theorem angular_rep [VelocityKit] {o : ∀ i, Score2 (L i)}
    {p : UltraLimit U.ultra 1 o} (hp : Represents Y p)
    {ξ η : Tits (UltraLimit U.ultra 1 o)}
    (hξ : TitsRep (fun i => radialEnd (D i)) ξ)
    (hη : TitsRep (fun i => radialEnd (E i)) η) :
    Angular U Y D E ∧ dPair U Y D E = ξ.tpair η p := by
  have hrξ (t) : Represents (fun i => Y i + (D i).scale t) (ξ.ray p t) := by
    simpa only [radialEnd_ray, Score2.coneAdd_eq, Score2.dilate_eq] using hξ hp t
  have hrη (t) : Represents (fun i => Y i + (E i).scale t) (η.ray p t) := by
    simpa only [radialEnd_ray, Score2.coneAdd_eq, Score2.dilate_eq] using hη hp t
  have hsξ : dist ξ 0 = speed U D := by
    symm
    apply Tendsto.limUnder_eq
    simpa only [Pi.one_apply, NNReal.coe_one, one_mul, radialEnd_speed] using hξ.speed
  have hsη : dist η 0 = speed U E := by
    symm
    apply Tendsto.limUnder_eq
    simpa only [Pi.one_apply, NNReal.coe_one, one_mul, radialEnd_speed] using hη.speed
  obtain ⟨hp', d, hd', heq⟩ := VelocityKit.tangent p ξ η

  have pair : RightLimit U
      (fun t i => ((Y i + (E i).scale t).pair (D i) - (Y i).pair (D i)) / t)
      (ξ.tpair η p) := by
    refine .of (fun t => ?_) hp'
    simpa only [Pi.one_apply, NNReal.coe_one, one_pow, one_mul, radialEnd_busemann,
      Score2.pairing_eq, neg_sub] using (hξ.busemann hp (hrη t)).neg.div_const t
  have dlim : RightLimit U (fun t i => Bins.rayDist (Y i) (D i) (E i) t) d := by
    refine .of (fun t => ?_) hd'
    simpa only [Pi.one_apply, NNReal.coe_one, one_mul, Bins.rayDist] using
      ((hrξ t).tendsto_dist (hrη t)).div_const t
  have ep : dPair U Y D E = ξ.tpair η p := pair.outer.limUnder_eq
  have ed : dDist U Y D E = d := dlim.outer.limUnder_eq
  refine ⟨?_, ep⟩
  exact ⟨ep.symm ▸ pair, ed.symm ▸ dlim, by rw [ep, ed, ← hsξ, ← hsη]; exact heq⟩

theorem Tame.radial (hd : Tame U D) : UltraBound U.ultra 1 0 (fun i => radialEnd (D i)) := by
  simpa only [UltraBound, Pi.zero_apply, radialEnd_speed] using hd.bound

variable [VelocityKit]

/-- Physical right derivatives are well-defined and satisfy the
polarization formula. -/
theorem angular (Y : ∀ i, Score2 (L i)) (hd : Tame U D) (he : Tame U E) :
    Angular U Y D E :=
  (angular_rep represents_zero (titsRep_lim hd.radial) (titsRep_lim he.radial)).1

/-- Compute the derivative from any realization of the rays;
requires only representation of ray distances at fixed times. -/
theorem dPair_eq_tpair (hd : Tame U D) (he : Tame U E)
    {X : Type} [MetricSpace X] [CAT0 X] {p : X} {ξ η : Tits X}
    (sd : Tendsto (fun i => dist (D i) 0) U.f (𝓝 (dist ξ 0)))
    (se : Tendsto (fun i => dist (E i) 0) U.f (𝓝 (dist η 0)))
    (hr : ∀ t : ℝ, 0 < t → Tendsto
      (fun i => dist (Y i + (D i).scale t) (Y i + (E i).scale t))
      U.f (𝓝 (dist (ξ.ray p t) (η.ray p t)))) :
    dPair U Y D E = ξ.tpair η p := by
  obtain ⟨_, d, ht, heq⟩ := VelocityKit.tangent p ξ η
  have ed : dDist U Y D E = d := by
    apply Tendsto.limUnder_eq
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((hr t ht).div_const _).limUnder_eq.symm
  have ang := (angular Y hd he).dist_sq
  rw [ed, tendsto_nhds_unique hd.tendsto sd, tendsto_nhds_unique he.tendsto se] at ang
  linarith only [ang, heq]

variable {Z : ∀ i, Score2 (L i)}

omit [VelocityKit] in
theorem rayDist_le {S : Type} [CompleteLattice S] [Ranked S] [CutOK S]
    (Y Z D E : Score2 S) {t : ℝ} (ht : 0 < t) :
    Bins.rayDist Y D E t ≤ Bins.rayDist Z D E t + 2 * dist Y Z / t := by
  unfold Bins.rayDist
  rw [← add_div, two_mul]
  refine div_le_div_of_nonneg_right
    ((dist_triangle4_left (Z + D.scale t) (Z + E.scale t) _ _).trans ?_) ht.le
  have h (F : Score2 S) : dist (Z + F) (Y + F) ≤ dist Y Z := by
    rw [dist_comm Y]
    simpa [Score2.coneAdd_eq] using dist_coneAdd_le Z F Y F
  exact add_le_add le_rfl (add_le_add (h _) (h _))

theorem dDist_le_near (hd : Tame U D) (he : Tame U E)
    (hy : Tendsto (fun i => dist (Y i) (Z i)) U.f (𝓝 0)) :
    dDist U Y D E ≤ dDist U Z D E := by
  have h := (angular Y hd he).distance
  have k := (angular Z hd he).distance
  refine le_of_tendsto_of_tendsto h.outer k.outer ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hlu := (k.inner t).add ((hy.const_mul 2).div_const t)
  rw [mul_zero, zero_div, add_zero] at hlu
  exact le_of_tendsto_of_tendsto' (h.inner t) hlu (fun i => rayDist_le _ _ _ _ ht)

theorem dPair_eq_near (hd : Tame U D) (he : Tame U E)
    (hy : Tendsto (fun i => dist (Y i) (Z i)) U.f (𝓝 0)) :
    dPair U Y D E = dPair U Z D E := by
  have e : dDist U Y D E = dDist U Z D E :=
    le_antisymm (dDist_le_near hd he hy)
      (dDist_le_near hd he (hy.congr fun i => dist_comm ..))
  have eq := (angular Y hd he).dist_sq
  rw [e, (angular Z hd he).dist_sq] at eq
  linarith

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
