/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Flap

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open ScaleSeq Param Filter Ballet St

namespace Cab

variable {F : Cab z} {ε : ℝˢ} (f : F.Flight ε)
variable (q : Strip) (d : Recipe)
local notation "g" => z.main.G
local notation "ι" => z.main.G.ofReal
local notation "δ" => q.δ d
local notation "s" => q.slot ε
local notation "T" => tempo d ε


abbrev lead (F : Cab z) (q : Strip) (d : Recipe) (ε : ℝˢ) (p : Param) (u) :=
  (F.stage ε (std p) (q.slot ε)).run (iconst _ (tempo d ε*u))

namespace Flight
local notation "L" => F.lead q d ε

omit [PlaceAPI] in
private lemma adjust {G : Scale} (gg : deskScale ≤ G) (h : Pace ε) (x : G.R) {k}
    (e : x^2 =ₐ[(G.res ε)⁻¹] G.res k) (m : G.Mod k) :
    (G.res ε⁻¹ * x).val ^ 2 =ₐ[ε⁻¹] k / ε^2 := by
  have v (x : G.R) : (x^2).val = x.val^2 := by rw [sq,sq]; rfl
  rw [←v]
  rw [mul_pow,div_eq_mul_inv,mul_comm k,← inv_pow]
  have t : G.res ε⁻¹ ^ 2 * x^2 =ₐ[(G.res ε)⁻¹] G.res (ε⁻¹ ^ 2 * k) := by
    rw [Scale.res_mul (by trop) m,Scale.res_pow (by trop)]
    exact e.mul_left (by rtrop)
  rtrop

variable {p p' : Param} {u v : ℝˢ}
include f

lemma tempo_tiny (mu : u ≼ 1) : T*u ≺ 1 := by
  unfold tempo
  trop only [f.pace,mu]

lemma lead_curve (hp : p.θ = 0) (hp' : p'.θ = 0) (mu : u ≼ 1) (mv : v ≼ 1) :
    ((L p u).nd (L p' v)).val ^ 2 =ₐ[ε⁻¹]
      q.curve wing z.rankR (T*(u-v)) p p' / ε^2 := by
  have t := Flight.pair q f p p' hp hp' (tempo_tiny f d mu) (tempo_tiny f d mv)
  rw [← mul_sub] at t
  have m := q.curve_st wing (tempo_tiny f d (u:=u-v) (by trop only [mu,mv])) z.rankR p p'
  rw [lead,lead,F.run_scalar f.pace.eps,F.run_scalar f.pace.eps]
  rw [Flag.nd_def, Flag.unitPt_scale, Flag.unitPt_scale,Arena.Pt.d_smul,
    max_eq_left (by rtrop only [f.pace])]
  exact adjust (G:=g) (by trop only) f.pace _ t (by trop only [m])

lemma lead_gentle (mu : u ≼ 1) (mv : v ≼ 1) :
    ((L (y 0) u).nd (L (y 0) v)).val ^ 2 =ₐ[2]
      q.thrust * (std δ * (u-v))^2 :=
  (by trop only [f.pace, lead_curve f q d (p:=y 0) (p':=y 0) rfl rfl mu mv] :
    _ =ₐ[2] q.curve wing z.rankR (T*(u-v)) (y 0) (y 0) / ε^2).trans
    (q.curve_gentle_eq d z.rankR f.pace (by trop only [mu,mv]))

lemma lead_same (hp : Still p) (mu : u ≼ 1) (mv : v ≼ 1) :
    ((L p u).nd (L p v)).val ^ 2 ≤ₐ[2] 2 * (std δ * (u-v))^2 := by
  have h := q.curve_paced d z.rankR f.tone.pos hp hp (u-v)
  rw [dsq_self,show std (0:ℝ) = 0 by standardize; rfl, sub_zero] at h
  trop only [h,f.pace,lead_curve f q d hp.1 hp.1 mu mv]

lemma lead_increment (hp : Still p) (hp' : Still p') (mu : u ≼ 1) :
    Capped ((L p u).nd (L p' (u+1)) ^ 2 - (L p u).nd (L p' u) ^ 2)
       (2 * (q.δ d)^2) := by
  have t := lead_curve f q d hp.1 hp'.1 mu (by trop only [mu] : u+1 ≼ 1)
  have k := lead_curve f q d hp.1 hp'.1 mu mu
  rw [sub_self,mul_zero,q.curve_zero] at k
  have e := q.curve_paced d z.rankR f.tone.pos hp hp' (u-(u+1))
  rw [show 2*(std δ * (u-(u+1)))^2 = std (2*δ^2) by standardize; ring] at e
  unfold Capped
  rw [sub_div] at e
  change _ ≤ₐ[2] ι (2*(q.δ d)^2)
  rtrop only [t,k,e,f.pace]

omit [PlaceAPI] f in
private lemma root_le {x y : ℝˢ} (h : x^2 ≤ₐ[2] y^2) (p : 0 ≤ y) :
    x ≤ₐ[2] y := by
  rw [AlmostLE,sq_sub_sq] at h; trop

lemma lead_lip (hp : Still p) (mu : u ≼ 1) (mv : v ≼ 1)
    {K : ℝ} (hk : 2 ≤ K) :
    (L p u).nd (L p v) ≤ₐ[2] ι (K * δ) * z.main.G.res |u-v| := by
  have h : ((L p u).nd (L p v)).val ≤ₐ[2] std (K*δ) * |u-v| := by
    refine root_le ((lead_same f q d hp mu mv).trans (AlmostLE.of_le ?_)) ?_
    · standardize
      rw [mul_pow (K*δ),sq_abs,mul_pow K,mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_right (by push_cast; nlinarith) (sq_nonneg _)
    · standardize; have := q.δ_pos d
      have : 0 ≤ K := by linarith
      positivity
  rw [← Scale.res_std, ← Scale.res_mul (by trop only) (by trop only [mu,mv])]
  rtrop only [h,mu,mv]

lemma lead_line :
    ∃ A : ℝ, 0 ≤ A ∧ A ≤ 2 ∧ ∀ u v, u ≼ 1 → v ≼ 1 →
      (L (y 0) u).nd (L (y 0) v) =ₐ[2] ι (A * δ) * z.main.G.res |u-v| := by
  let A := Real.sqrt (sts q.thrust)
  have b := q.thrust_bounds
  have t : HasSt q.thrust (sts q.thrust) := has_sts (by trop only [b])
  have i : 0 ≤ sts q.thrust ∧ sts q.thrust ≤ 2 := by
    shadow_part ℝˢ [t]; trop only [b]
  have c : 0 ≤ A := Real.sqrt_nonneg _
  have e : A ^2 = sts q.thrust := Real.sq_sqrt i.1
  refine ⟨A,c, by nlinarith, ?_⟩
  intro u v mu mv
  have w : q.thrust =ₐ[2] std (A ^ 2) := by rw [e]; exact t
  have j : ((L (y 0) u).nd (L (y 0) v)).val ^ 2 =ₐ[2] (std (A*δ)*|u-v|)^2 := by
    rw [show (std (A*δ)*|u-v|)^2 = std (A^2) * (std δ * (u-v))^2 by
      standardize; rw [mul_pow (A*δ),sq_abs]; ring]
    exact (lead_gentle f q d mu mv).trans (w.mul_right (by trop only [mu,mv]))
  rw [← Scale.res_std, ← Scale.res_mul (by trop only) (by trop only [mu,mv])]
  rtrop only [mu,mv,
    root_le j.le (by standardize; have := q.δ_pos d; positivity),
    root_le j.symm.le (Flag.nd_nonneg ..)]
