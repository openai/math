module

public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.TorusCap.NullHomotopy
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Monopole.SpinCover
import OAI.Yamabe.Monopole.GaugeCoverSmooth
import OAI.Yamabe.Monopole.QuaternionSphereMaps
import OAI.Yamabe.Monopole.TorusNullHomotopy
import OAI.Yamabe.Clutching.TorusLift
import OAI.Yamabe.Manifolds.TorusBasic

/-!
Diagonal loops realizing the two winding classes give toral representatives for maps out of
a two-torus.
-/

namespace OAI

noncomputable section

namespace Yamabe.Polarization.ToralWinding

open Manifolds Monopole TorusCap Winding
open scoped unitInterval

private def HasDiagonalGauge (g : SpinGaugeGroup) : Prop :=
  ∃ s t, g = SpinGaugeGroup.proj (s, DiagonalTorus.gauge t)

private theorem HasDiagonalGauge.mul {g h} (hg : HasDiagonalGauge g) (hh : HasDiagonalGauge h) :
    HasDiagonalGauge (g * h) := by
  obtain ⟨s, t, rfl⟩ := hg
  obtain ⟨s', t', rfl⟩ := hh
  exact ⟨s * s', t * t', by rw [map_mul, ← map_mul]; rfl⟩

private abbrev UniversalGroup := Spin4 × UniversalGaugeCover

private def π : UniversalGroup →G SpinGaugeGroup :=
    SpinGaugeGroup.proj.comp ((SmoothGroupHom.id Spin4).prodMap UniversalGaugeCover.toGaugeGroup)

private theorem isCoveringMap : CoveringHom π.toMonoidHom := by
  refine (SpinGaugeGroup.proj_isCover.comp (q := (SmoothGroupHom.id Spin4).prodMap UniversalGaugeCover.toGaugeGroup) ?_).cover
  obtain ⟨g, hg, hl, hr⟩ := UniversalGaugeCover.cover.loc
  refine ⟨Function.surjective_id.prodMap UniversalGaugeCover.cover.surj, (fun x ↦ (x.1, g x.2)),
    smoothAt_fst.prodMk (hg.comp_of_eq smoothAt_snd rfl), ?_, ?_⟩
  · filter_upwards [(continuous_snd.tendsto (1 : UniversalGroup)).eventually hl] with x hx
    exact Prod.ext rfl hx
  · filter_upwards [(continuous_snd.tendsto (1 : Spin4 × GaugeGroup)).eventually hr] with x hx
    exact Prod.ext rfl hx

private theorem hasDiagonalGauge_proj (s : Spin4) (g : UniversalGaugeCover)
    (hg : ∀ i, UniversalGaugeCover.pr i g ∈ Sp1.diag.range) : HasDiagonalGauge (π (s, g)) := by
  choose z hz using hg
  let d : DiagonalTorus := Fin.snoc z (CoveringGaugeGroup.last (UniversalGaugeCover.toLift g))
  refine ⟨s, d, ?_⟩
  have eq : DiagonalTorus.lift d = UniversalGaugeCover.toLift g := by
    apply CoveringGaugeGroup.ext
    · simp [d, hz]
    · exact Fin.snoc_last (α := fun _ : Fin 4 ↦ Circle) _ z
  exact congrArg (fun x ↦ SpinGaugeGroup.proj (s, GaugeGroup.proj x)) eq.symm

/-- A one-parameter subgroup to a central unit, through the diagonal torus. -/
private theorem diagonal_path {u : Sp1} (h : ∀ b, Commute u b) :
    ∃ f : ℝ → Sp1, Smooth ⊤ f ∧ f 0 = 1 ∧ (∀ t, f (t + 1) = f t * u) ∧
      ∀ t, f t ∈ Sp1.diag.range := by
  let i : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hi : i ^ 2 ≠ 1 := by
    intro e
    have := congrArg (fun z : Circle ↦ (z : ℂ)) e
    rw [Circle.coe_pow] at this
    norm_num [i] at this
  obtain ⟨z, rfl⟩ := ((Sp1.commute_diag _ i).mp (h _).symm).resolve_left hi
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  refine ⟨fun t ↦ Sp1.diag (Circle.exp (t * θ)),
    Sp1.smooth_diag.comp (CircleLie.smooth_exp.comp (.of_contDiff (contDiff_id.mul contDiff_const))),
    by simp, ?_, fun t ↦ ⟨_, rfl⟩⟩
  intro t
  simp only [add_mul, one_mul, Circle.exp_add, map_mul]

/-- Simultaneous diagonal paths in the group upstairs. -/
private theorem path {u : UniversalGroup} (hu : π u = 1) :
    ∃ h : ℝ → UniversalGroup, Smooth ⊤ h ∧ h 0 = 1 ∧ (∀ t, h (t + 1) = h t * u) ∧
      ∀ t, HasDiagonalGauge (π (h t)) := by
  have hc := isCoveringMap.ker_central hu
  obtain ⟨a, sa, a0, a1, -⟩ := diagonal_path (u := u.1.1) fun x ↦
    congrArg (fun p : UniversalGroup ↦ p.1.1) (hc ((x, 1), 1)).eq
  obtain ⟨b, sb, b0, b1, -⟩ := diagonal_path (u := u.1.2) fun x ↦
    congrArg (fun p : UniversalGroup ↦ p.1.2) (hc ((1, x), 1)).eq
  choose f sf f0 f1 fd using (fun i ↦ diagonal_path (u := UniversalGaugeCover.pr i u.2) fun x ↦
    congrArg (fun p : UniversalGroup ↦ UniversalGaugeCover.pr i p.2) (hc (1, .mk (fun _ ↦ x) 0)).eq)
  refine ⟨fun t ↦ ((a t, b t), .mk (fun i ↦ f i t) (t * u.2.last)),
    (sa.prodMk sb).prodMk (UniversalGaugeCover.smooth_iff.mpr ⟨sf, .of_contDiff (contDiff_id.mul contDiff_const)⟩),
    Prod.ext (Prod.ext a0 b0) (UniversalGaugeCover.ext f0 (zero_mul _)), ?_,
    fun t ↦ hasDiagonalGauge_proj _ _ (fun i ↦ fd i t)⟩
  intro t
  refine Prod.ext (Prod.ext (a1 _) (b1 _)) (UniversalGaugeCover.ext (fun i ↦ f1 i t) ?_)
  simp [add_mul]

private abbrev A := UnitAddCircle
private abbrev loop (t : I) : A := (t : ℝ)

private theorem realize {u : UniversalGroup} (hu : π u = 1) :
    ∃ f : A → SpinGaugeGroup, Smooth ⊤ f ∧ f 0 = 1 ∧ liftedEndpoint π (f ∘ loop) = u ∧ ∀ x, HasDiagonalGauge (f x) := by
  obtain ⟨h, sh, h0, h1, hg⟩ := path hu
  have per : Function.Periodic (π ∘ h) 1 := fun t ↦ by simp [h1, hu]
  refine ⟨per.lift, smooth_via_circle_iff.mpr (π.smooth.comp sh), ?_, ?_, ?_⟩
  · change π (h 0) = 1
    rw [h0, map_one]
  · have e := isCoveringMap.wind_of_lift (γ := per.lift ∘ loop)
      (sh.continuous.comp continuous_subtype_val) (fun _ ↦ rfl)
    exact e.trans (by simpa using (show (h 0)⁻¹ * h (0 + 1) = u by rw [h1, inv_mul_cancel_left]))
  · intro x
    rw [← coe_circleLog x]
    exact hg _

/-- Match a single winding. -/
private theorem match_winding {f : A → SpinGaugeGroup} (cf : Continuous f) :
    ∃ g : A → SpinGaugeGroup, Smooth ⊤ g ∧ g 0 = 1 ∧
      liftedEndpoint π (fun t ↦ (f (loop t))⁻¹ * g (loop t)) = 1 ∧ ∀ x, HasDiagonalGauge (g x) := by
  have c : Continuous loop := (AddCircle.continuous_mk' _).comp continuous_subtype_val
  have e : loop 0 = loop 1 := by simp [loop]; exact (AddCircle.coe_period _).symm
  have e' : (f ∘ loop) 0 = (f ∘ loop) 1 := congrArg f e
  obtain ⟨g, sg, g0, wg, hg⟩ := realize (isCoveringMap.proj_wind_loop (cf.comp c) e')
  refine ⟨g, sg, g0, ?_, hg⟩
  exact (isCoveringMap.wind_mul (cf.comp c).inv (sg.continuous.comp c) (congrArg Inv.inv e')).trans <|
    (congrArg₂ (· * ·) (isCoveringMap.wind_inv (cf.comp c) e') wg).trans (inv_mul_cancel _)

private theorem lift_nullhomotopic (f : A × A → UniversalGroup) (cf : Continuous f) :
    HomotopicToOne f := by
  obtain ⟨a⟩ := Sp1.torus_null ⟨_, cf.fst.fst⟩
  obtain ⟨b⟩ := Sp1.torus_null ⟨_, cf.fst.snd⟩
  obtain ⟨c, hc, c0, c1⟩ := UniversalGaugeCover.torus_null _ cf.snd
  exact ⟨_, (a.continuous.prodMk b.continuous).prodMk hc,
    fun x ↦ Prod.ext (Prod.ext (a.apply_zero _) (b.apply_zero _)) (c0 x),
    fun x ↦ Prod.ext (Prod.ext (a.apply_one _) (b.apply_one _)) (c1 x)⟩

/-- Every continuous two-torus family in the combined group is homotopic to a
smooth family whose values have representatives with diagonal gauge part. -/
public theorem toral_representative {f : UnitAddCircle × UnitAddCircle → SpinGaugeGroup}
    (cf : Continuous f) :
    ∃ g : UnitAddCircle × UnitAddCircle → SpinGaugeGroup, Smooth ⊤ g ∧
      HomotopicToOne (fun x ↦ (f x)⁻¹ * g x) ∧ ∀ x, ∃ s t, g x = SpinGaugeGroup.proj (s, DiagonalTorus.gauge t) := by
  obtain ⟨a, sa, a0, wa, ha⟩ :=
    match_winding (cf.comp (continuous_id.prodMk (continuous_const (y := 0))))
  obtain ⟨b, sb, b0, wb, hb⟩ :=
    match_winding (cf.comp ((continuous_const (y := 0)).prodMk continuous_id))
  have sm := (sa.comp smooth_fst).gmul (sb.comp smooth_snd)
  refine ⟨_, sm, ?_, fun x ↦ (ha x.1).mul (hb x.2)⟩
  refine (Clutching.TorusLift.null_iff isCoveringMap lift_nullhomotopic (cf.inv.mul sm.continuous)).mpr ⟨?_, ?_⟩
  · simpa only [Function.comp_apply, id_eq, Pi.mul_apply, b0, mul_one] using! wa
  · simpa only [Function.comp_apply, id_eq, Pi.mul_apply, a0, one_mul] using! wb

end Yamabe.Polarization.ToralWinding

end

end OAI
