module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Source
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.RayWave
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Output

/-!
# Orbit law from focusing and rigidity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set _root_.MeasureTheory
open scoped ENNReal Analysis.Langlands.Frobenius

def suGreen (t : ℝ) : SU2 → ℝ := SU2.poisson (Real.exp (-t/2))

structure SuGreenLaw : Prop extends Green suGreen where
  bound {t} (ht : 0 < t) (x) : suGreen t x ≤ ((1 - Real.exp (-t/2))^2)⁻¹

lemma su_green_law [IsCompactLie SU2] (pp : PoissonPW) : SuGreenLaw := by
  let σ := ContinuousMonoidHom.id SU2
  have p := pp (σ:=σ) (fun x => ⟨x,rfl⟩)
  have eq : suGreen = pDensity σ := by
    funext t x
    change suGreen t x = SU2.poissonPush id _ _
    have e : Function.invFun id x = x := Function.leftInverse_invFun Function.injective_id x
    simp [SU2.poissonPush,suGreen,not_subsingleton,Function.injective_id,e]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [eq]; exact fun ht => p.continuous ht
  · intro t ht X
    rw [eq,row,haar_cen_integral, ← p.fourier ht.le X, pMeasure,
      integral_withDensity_eq_integral_toReal_smul (p.measurable ht.le).ennreal_ofReal
        (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    · simp only [ENNReal.toReal_ofReal (p.nonneg ht.le _)]
    · exact (p.continuous ht).smul (continuous_ρ X)
  · rw [eq]; exact fun ht => p.bound ht

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D]
  [Setup D] [AtInfinity D]

variable {E : Experiments D} {F : RealField D G} {c : ℝ → G} {d : UDual G → ℝ}


omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma Rods.pull {f : ℝ → G → ℝ} (h : Rods f) {H : Type} [Group H] (p : H →* G) :
    Rods (fun t x => f t (p x)) where
  lower ha x y := by simpa [rod] using h.lower ha (p x) (p y)
  diag ha x := by simpa [rod] using h.diag ha (p x)
  triangle ha hb x y z := by simpa [rod] using h.triangle ha hb (p x) (p y) (p z)

theorem Model.orbit [RowPW SU2] [T2Space G] [RowPW G] (h : Model E F c d)
    (rays : RayTheorem) (focus : Focus) (rigidity : Rigidity) (green : SuGreenLaw) :
    OrbitLaw F c := by
  obtain ⟨_,r,peak,f,wave,rod⟩ := rays E F c d h
  obtain ⟨P,a,_,move,normal,orbit⟩ := focus _ _ _ peak
  have rigid : P.Rigid :=
    rigidity P _ (by simpa using orbit f wave 1) (rod.pull a.toMonoidHom)
  obtain ⟨σ,surj⟩ := rigid.1
  refine ⟨r.symmetry, fun x => ?_⟩
  let q (p : kerTime D × G) := p.2⁻¹ * x
  let k (p : kerTime D × G) t s := ray F c p.1 t (q p * a (σ s))
  have spec p : Spectrum dimExp (k p) :=
    (rigid.spectrum (orbit _ (r.wave p.1) (q p))).pull_dim σ surj
  have sh p : Shell (k p) := (r.shell p.1).pull _
  have ck : Continuous (fun p => k p 1) :=
    continuous_pi fun _ => (continuous_ray_angle one_ne_zero).comp
      (continuous_fst.prodMk ((continuous_snd.inv.mul continuous_const).mul continuous_const))
  obtain ⟨η,ce,e⟩ := green.toGreen.parameter spec sh ck
  let ψ : SU2 →ₜ* G :=
    { toFun := fun s => x * a (σ s) * x⁻¹
      continuous_toFun := by fun_prop
      map_one' := by simp
      map_mul' := by intros; simp [mul_assoc] }
  have eq s : ψ s * x = x * a (σ s) := inv_mul_cancel_right ..
  refine ⟨ψ,η,?_,?_,ce,?_⟩
  · intro g hg s
    have cn : Continuous (fun g => x⁻¹*g*x) := by fun_prop
    have n : x⁻¹*g*x ∈ connectedComponent (1:G) := by
      simpa using cn.image_connectedComponent_subset 1 (mem_image_of_mem _ hg)
    obtain ⟨b,hb⟩ := normal _ n (σ s)
    obtain ⟨t,rfl⟩ := surj b
    refine ⟨t, ?_⟩
    change x * a (σ t) * x⁻¹ = g * (x * a (σ s) * x⁻¹) * g⁻¹
    rw [hb]
    group
  · obtain ⟨b,m⟩ := move
    obtain ⟨s,rfl⟩ := surj b
    refine ⟨s,?_⟩
    rw [eq,← F.gauge x⁻¹,inv_mul_cancel_left,inv_mul_cancel]
    exact m
  · intro l y μ
    rw [← e]
    simp only [Potential,eq,← mul_assoc, funext_iff]
    rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma OrbitLaw.ray_le (law : OrbitLaw F c) (green : SuGreenLaw)
    (l : kerTime D) {t} (ht : 0 < t) (g) :
    ray F c l t g ≤ ((1 - Real.exp (-t/2))^2)⁻¹ := by
  obtain ⟨a,η,_,_,_,e⟩ := law.2 g
  have w := (e l 1 _).mpr rfl t ht 1
  simp only [map_one, inv_one,one_mul] at w
  rw [w]
  exact (η _).le ((green.continuous ht).comp (continuous_inv.mul continuous_const))
    (fun _ => green.bound ht _)

lemma Model.bound (h : Model E F c d) (law : OrbitLaw F c) (green : SuGreenLaw) :
    RealBound D := by
  let s := {g : D | 0 < time g}
  have m : MeasurableSet s := isOpen_Ioi.preimage continuous_time |>.measurableSet
  have w := h.diagonal 1
  simp only [RealField.kernel,allowed_one,RealField.density,RealField.offset,
    sub_self,shift_zero,one_mul] at w
  change lam.restrict s ≤ _
  have i : s ∩ off = s := inter_eq_left.mpr (fun _ ht => ne_of_gt ht)
  rw [← show (lam.restrict off).restrict s = lam.restrict s by
        rw [Measure.restrict_restrict m,i],
    ← w,restrict_withDensity m,Measure.restrict_restrict m,i]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem m] with g hg
  apply ENNReal.ofReal_le_ofReal
  simpa [ray, ← tap_gauge F (c (time g)) 1 1] using
    law.ray_le green (ang g) (show 0 < time g from hg) (c (time g))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
