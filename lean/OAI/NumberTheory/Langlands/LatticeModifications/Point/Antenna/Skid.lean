module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Icicle
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Drifts

/-!
# Near coverage on skates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}

namespace Antenna

open FieldSetup Real

private lemma cushion_exists {θ ν : ℝ} (hθ : θ < 1) (hν : 0 < ν) (L : ℝ) :
    ∃ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ m in comap Micro.M atTop,
      2/(Rates.rawCap m)^10 + (ε+10*m.soot)^2 * L / (2*(1-θ)) ≤ (1-θ)*ν := by
  have hs : Tendsto Micro.soot (comap Micro.M atTop) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_comap))
  have lim : Tendsto (fun x : ℝ => x^2 * L / (2*(1-θ))) (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((t.pow 2).mul_const L).div_const (2*(1-θ))
  obtain ⟨ε,hε,he⟩ := (eventually_mem_set.mpr (Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)) |>.and
    (lim.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hθ) hν)))).exists
  exact ⟨ε,hε, ((tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop
    ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp rawCap_top)).add
    ((((hs.const_mul 10).const_add ε).pow 2 |>.mul_const L).div_const (2*(1-θ)))).eventually
      (ge_mem_nhds (by simpa using he))⟩

variable [GenericKit.{0}] [VelocityKit.{0}]
    (a : Antenna S B b f t) {i : a.I}
    (s : Skater S f D (a.s.m D i))
    (θ r ν ε L c₀ : ℝ)

structure Skid : Prop where
  θ_gt : 0 < θ
  θ_lt : θ < 1
  eps : ε ∈ Set.Icc (0:ℝ) 1
  insured : s.Insured a.span a.s.u θ r ν
  speed : a.PaidThrough θ r i
  big (p) : θ*a.span p ≤ s.cap^3
  margin : 1/s.cap ≤ ν
  cushion :
    2/s.cap^10 + (ε+10*(a.s.m D i).soot)^2 * L / (2*(1-θ)) ≤ (1-θ)*ν
  ring : (s.raw t).Ringer S (a.s.m D i) (a.s.m D i).coarse c₀
      (fun j => (a.s.m D i).rowScale (s.proj.hire.finer j))
  funnel : ∀ {x}, x ∈ S.chart.cube (20*(a.s.m D i).coldSide) →
      ∀ {y}, y ∈ S.chart.cube s.rink.r →
      x⁻¹ * y ∈ S.chart.cube (c₀*ε^16*((a.s.m D i).rowScale false))

namespace Skid

variable {a s θ r ν ε L c₀} (v : a.Skid s θ r ν ε L c₀)
    {h : a.s.Wears D} {c : a.Center i} {client} {A K n}
    (z : a.Glide h c client s A K n L)

include v z

private lemma near_contacts [HaveKinematics] (law : PerBeam S)
    {d x g} (hx : a.Admitted h c d x g)
    {φ} (close : φ⁻¹ * a.residual client x g ∈ S.chart.cube
      (c₀ * ε^16 * (a.s.m D i).rowScale false))
    {j p} (point : s.Pointed j p r) :
    Contacts S s.proj.g (some (s.right j)) (a.film s.proj x)
      (a.lampFilm h c s.proj φ) (θ*a.span p*d)
      (fun k => c₀ * ε^16 * (a.s.m D i).rowScale (s.proj.hire.finer k)) := by
  intro k
  have ho := A.ordered _ (show a.tone s.proj k ∈ A.colors by
    rw [z.tone _ k]; exact z.color_mem)
  have hu := mul_pos v.θ_gt (a.span_pos p)
  refine ⟨_, ?_, a.see_beam law h s.proj hx φ k ho (mul_pos hu hx.pos) ?_⟩
  · rw [z.sound.badge _ k, mul_inv_rev, mul_assoc]
    simp only [point.coarse k]
    exact close
  intro q hq
  rw [point.reads] at hq
  rw [dial,z.tone _ k,point.variant]
  let e := S.clock.speed (S.dial (a.color i) none).color q
  have he : 0 < e := inv_pos.mpr (exp_pos _)
  have hd := hx.pos
  calc
    _ ≤ θ * a.span p * d * exp r * e := by gcongr; exact (point.recut k).2
    _ = θ * a.span q * exp r * e * d := by rw [a.span_eq hq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (v.speed _) hd.le

private lemma trim {j : s.spokes.I} (h : ν ≤ s.spokes.loss j) :
    θ*s.spokes.loss j ≤
      (s.panel.loss (s.right j) - 2/s.cap^10) -
        (ε+10*(s.raw t).zoom.soot)^2 * s.proj.g.mass (a.s.m D i) (some (s.right j)) /
          (2*(1-θ)) := by
  rw [(s.layout_right j).mass]
  have hm : (s.spokes.tray j).mass ≤ L := by
    refine le_trans (Finset.single_le_sum (f := fun i => (s.spokes.tray i).mass)
      (fun i _ => ?_) (Finset.mem_univ j)) z.sound.near.mass
    exact Finset.sum_nonneg fun k _ => ((s.spokes.tray i).wt_pos k).le
  have ht := sub_pos.mpr v.θ_lt
  refine le_trans (b := (s.spokes.loss j - 2/s.cap^10) -
    (ε+10*(a.s.m D i).soot)^2 * L / (2*(1-θ))) ?_ ?_
  · linarith [v.cushion,mul_le_mul_of_nonneg_left h ht.le]
  · exact sub_le_sub le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) (by positivity))

lemma shields [HaveKinematics] (law : PerBeam S) : a.Shields c s.request := by
  intro d hd x hx camera act
  apply Shot.Drowns.raw _ act
  obtain ⟨g,xg⟩ := a.admitted h z.shift.on hd hx
  obtain paid | ⟨φ,hφ,w,wp,wg⟩ := z.dichotomy xg
  · exact paid
  have close := v.funnel wp wg
  rw [mul_inv_rev,inv_inv,mul_assoc _ w,mul_inv_cancel_left] at close
  obtain ⟨p,hp,hfee⟩ := v.insured φ hφ
  let fee (j) := θ^3 * (a.span (p j) * s.spokes.loss j)
  refine z.shift.drowns z.sound.sub hd hx
    (Sum.elim (fun _ => 0) (fun j => fee j*d)) ?_ ?_
  · rw [s.sum_bank]
    change a.s.u * d + d/s.cap ≤ ∑ _y : Fin s.rink.N, (0:ℝ) + ∑ j, fee j*d
    rw [Finset.sum_const_zero, zero_add, ← Finset.sum_mul,
      show d/s.cap = 1/s.cap*d by ring, ← add_mul]
    exact mul_le_mul_of_nonneg_right ((add_le_add le_rfl v.margin).trans hfee) hd.le
  rintro (y|j)
  · exact .inl le_rfl
  right
  have tile : φ ∈ s.panel.tiles (s.right j) := by
    rw [s.tiles_right,Finset.mem_singleton]
    exact Option.some.inj (hφ.symm.trans (s.eq_center j))
  refine ⟨φ,tile,?_⟩
  have hu := mul_pos (mul_pos v.θ_gt (a.span_pos (p j))) hd
  refine v.ring.rings z.shift.valid (z.customer_ready xg (s.right j))
    (fun k => z.shift.bulb (z.sound.sub _ tile) k)
    v.eps hu (mul_le_mul_of_nonneg_right (v.big _) hd.le)
    (v.near_contacts z law xg close (hp j).1) v.θ_gt v.θ_lt ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (v.trim z (hp j).2)
    (mul_pos hu v.θ_gt).le)
  change fee j*d ≤ _
  unfold fee
  exact le_of_eq (by ring)

end Skid

omit [VelocityKit] in
lemma skid_often [HaveTrajectory] [NegativeAPI]
    (h : a.s.Wears D) {θ r ν : ℝ} (hθ : 0 < θ) (ht : θ < 1)
    (hr : θ * exp r < 1) (hν : 0 < ν) (L : ℝ) :
    ∃ ε c₀, ∀ᶠ i in a.s.U.f, ∀ s : Skater S f D (a.s.m D i),
      s.Insured a.span a.s.u θ r ν → s.rink.r ≤ (a.s.m D i).coldSide →
      a.Skid s θ r ν ε L c₀ := by
  obtain ⟨ε,he,cushion⟩ := cushion_exists ht hν L
  obtain ⟨c₀,ring⟩ := (NegativeAPI.getGuard S t).contact
  have big : ∀ᶠ m in comap Micro.M atTop, ∀ p, θ*a.span p ≤ Rates.rawCap m^3 :=
    eventually_all.mpr fun _ =>
      (((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp rawCap_top).eventually
        (eventually_ge_atTop _))
  have funnel := Drifts.funnel S (mul_pos ring.pos (pow_pos he.1 16))
    S.okLie.chart_ok.toLocal
  refine ⟨ε,c₀,?_⟩
  have late := a.late h
  filter_upwards [a.paidThrough hr, late.eventually cushion, late.eventually ring.raw,
    late.eventually big, late.eventually funnel,
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (rawCap_top.comp late)).eventually
      (ge_mem_nhds hν)]
    with i paid cush raw big funn margin s insured small
  exact ⟨hθ,ht,⟨he.1.le,he.2⟩,insured,paid,big,margin,cush,raw _,
    fun hx _ hy => funn hx (S.chart.cube_mono small hy)⟩

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
