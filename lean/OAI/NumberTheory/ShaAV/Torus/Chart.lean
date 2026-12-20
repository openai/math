module
public import OAI.NumberTheory.ShaAV.Torus.Add
public import OAI.NumberTheory.ShaAV.Torus.Tools
public import OAI.NumberTheory.ShaAV.Torus.Exp
public import OAI.NumberTheory.ShaAV.Disc.Basic
import OAI.NumberTheory.ShaAV.Smooth.ParamsLinear

/-!
# Complex local chart

Use the local analytic disc at the identity. Strict differentiability of the
group law in ambient space, and metric estimates for the disc, suffice to
verify the first-order axiom of `LocalChart`.
-/

public section
noncomputable section

open Filter Topology Asymptotics
open OAI.NumberTheory.RankCircuits.EC

namespace SAV.AV.Params

attribute [local instance] PV.euclidean PV.euclid_compact AV.euclid_group

variable {X : AV} (p : X.Params)

private def matrix : (X.ι → ℂ) →L[ℂ] (Fin X.g → ℂ) :=
  p.lin.toContinuousLinearMap

private theorem eval_add :
    ∃ F : (X.ι → ℂ) × (X.ι → ℂ) → Fin X.g → ℂ,
      AnalyticAt ℂ F (X.aff 0 X.den, X.aff 0 X.den) ∧
      ∀ᶠ z : X × X in 𝓝 0, F (X.aff z.1 X.den, X.aff z.2 X.den) = p.eval (z.1 + z.2) := by
  obtain ⟨F,hF,he⟩ := X.analytic_add p.reg_zero.1 p.reg_zero.1 (k := X.den) (by simp)
  refine ⟨_, (p.matrix.analyticAt _).comp hF, ?_⟩
  filter_upwards [he] with z hz
  exact congrArg p.matrix hz

local notation "W" => World.inf 1

variable {p} {r : ℝ}

private theorem near (d : p.Disc W r) :
    ∀ᶠ x in 𝓝 0, X.chord W x 0 < r ^ 2 :=
  ((X.euclid_chord.comp (continuous_id.prodMk continuous_const)).tendsto 0).eventually
    (gt_mem_nhds (show X.chord W 0 0 < _ by rw [PV.chord_self]; exact pow_pos d.pos _))

private theorem small (d : p.Disc W r) :
    ∀ᶠ t : Fin X.g → ℂ in 𝓝 0, (W).sup t < r := by
  simp only [World.sup_one_eq_norm]
  exact (continuous_norm.tendsto _).eventually (gt_mem_nhds (by rw [norm_zero]; exact d.pos))

private theorem cont_disc (d : p.Disc W r) {t} (ht : (W).sup t < r) :
    ContinuousAt (p.disc W) t := by
  have hc := X.euclid_chord.comp (continuous_id.prodMk (continuous_const (y := p.disc W t)))
  change Continuous (fun x => X.chord W x (p.disc W t)) at hc
  refine Torus.tendsto_of_test hc (fun _ => (X.chord_eq_zero W).mp) ?_
  have hlim : Tendsto (fun s => ‖s - t‖ / r) (𝓝 t) (𝓝 0) := by
    have h := ((continuous_id.sub (continuous_const (y := t))).norm.div_const r).tendsto t
    simpa using h
  change Tendsto (fun s => X.chord W (p.disc W s) (p.disc W t)) _ _
  refine squeeze_zero' (.of_forall fun s => X.chord_nonneg W (p.disc W s) (p.disc W t)) ?_ hlim
  have hc' : Continuous (fun s : Fin X.g → ℂ => (W).sup s) := by
    simp only [World.sup_one_eq_norm]
    exact continuous_norm
  filter_upwards [(hc'.tendsto t).eventually (gt_mem_nhds ht)] with s hs
  rw [← World.sup_one_eq_norm]
  exact d.lip hs ht

private theorem eval_theta (d : p.Disc W r) :
    p.eval =Θ[𝓝 0] (fun x => X.chord W x 0) := by
  constructor
  · refine isBigO_iff.mpr ⟨r⁻¹, ?_⟩
    filter_upwards [near d] with x hx
    obtain ⟨t,ht,rfl⟩ := d.surj hx
    rw [d.eval ht, Real.norm_of_nonneg (X.chord_nonneg ..),
      ← div_eq_inv_mul, ← World.sup_one_eq_norm]
    exact d.antilip_zero ht
  · refine isBigO_iff.mpr ⟨r⁻¹, ?_⟩
    filter_upwards [near d] with x hx
    obtain ⟨t,ht,rfl⟩ := d.surj hx
    rw [d.eval ht, Real.norm_of_nonneg (X.chord_nonneg ..),
      ← div_eq_inv_mul, ← World.sup_one_eq_norm]
    exact d.lip_zero ht

private theorem eval_error (d : p.Disc W r) :
    (fun z : X × X => p.eval (z.1 + z.2) - p.eval z.1 - p.eval z.2) =o[𝓝 0]
      (fun z => p.eval z.2) := by
  obtain ⟨F,hF,he⟩ := p.eval_add
  have hx : Tendsto Prod.fst (𝓝 (0 : X × X)) (𝓝 0) := continuous_fst.continuousAt
  have hy : Tendsto Prod.snd (𝓝 (0 : X × X)) (𝓝 0) := continuous_snd.continuousAt
  have ha := X.euclid_aff p.reg_zero.1
  have hr := Torus.rectangle hF.hasStrictFDerivAt (ha.comp hx) (ha.comp hy)
  have hb := (X.theta_aff p.reg_zero.1 hy tendsto_const_nhds).2.trans
    ((eval_theta d).2.comp_tendsto hy)
  refine (hr.trans_isBigO hb).congr' ?_ EventuallyEq.rfl
  have h0 := he.self_of_nhds
  filter_upwards [he, (hx.prodMk_nhds tendsto_const_nhds).eventually he,
    (tendsto_const_nhds.prodMk_nhds hy).eventually he] with z hz hx' hy'
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero, zero_add, eval_zero] at hx' hy' h0
  rw [Function.comp_apply, Function.comp_apply, hz, hx', hy', h0, sub_zero]

/-- Complex local chart with first-order control on addition, comparable with chord. -/
theorem exists_localChart [DiscKit] (p : X.Params) :
    ∃ c : Torus.LocalChart X (Fin X.g → ℂ),
      c.coord =Θ[𝓝 0] (fun x => X.chord W x 0) := by
  obtain ⟨r,d⟩ := DiscKit.local_disc p W
  have hc := (p.matrix.continuous.tendsto _).comp (X.euclid_aff p.reg_zero.1)
  change Tendsto p.eval _ (𝓝 (p.eval 0)) at hc
  rw [eval_zero] at hc
  exact ⟨{
    coord := p.eval
    point := p.disc W
    coord_zero := p.eval_zero
    point_zero := d.zero
    left := (near d).mono fun _ => d.disc_eval
    right := (small d).mono fun _ => d.eval
    cont := hc
    cont' := (small d).mono fun _ => cont_disc d
    error := fun _ hε => isLittleO_iff.mp (eval_error d) hε
  }, eval_theta d⟩

end SAV.AV.Params
