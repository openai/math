module

public import OAI.NumberTheory.RankCircuits.Assembly.Probe
public import OAI.NumberTheory.RankCircuits.Assembly.Slant

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

open Param St Arena

variable {g : Scale} {A : Arena g} {V : A.Obj}
variable {r : ℝ}

/-- Xv,Yv for real v. Precision through powers of ε.
Only used at v=0 and v=G.v. `z` is horizontal (before dividing by √frequency).
-/
structure Swept (q : Strip) (D : Dial) (G : Gear r)
    (ε : g.R) (z : ℝˢ)
    (X Y : ℝ → V.Pt) (T : V.Pt) : Prop where
  hr : 0 < r
  pos : 0 < ε
  tiny : ε ≺ 1
  phase : HasSt (z/ε.val) 1
  xt (v) : T.d (X v)^2 =ₐ[ε⁻¹]
    g.res (q.curve D r z (x r G.m 0) (x r G.m v))
  yt (v) : T.d (Y v)^2 =ₐ[ε⁻¹]
    g.res (q.curve D r z (x r G.m 0) (y v))
  xy (v) : (Y v).d (X v)^2 =ₐ[ε⁻¹] g.ofReal (dsq r (x r G.m v) (y v))

namespace Swept

variable {q : Strip} {D : Dial} {G : Gear r} {ε : g.R} {z : ℝˢ}
    {X Y : ℝ → V.Pt} {T : V.Pt} (s : Swept q D G ε z X Y T)
include s

lemma z_tiny : z ≺ 1 := by
  have e : z = (z/ε.val)*ε.val := by rw [div_mul_cancel₀]; rtrop [s.pos]
  rw [e]
  rtrop [s.tiny,s.phase]

lemma z_ratio : HasSt (g.res z / ε) 1 := by
  have hz := s.z_tiny
  have p := s.pos
  rw [show g.res z / ε = g.res (z/ε.val) by rw [Scale.res_div,Scale.res_val] <;> rtrop]
  apply HasSt.val.mp
  exact s.phase.of_approx (by rtrop [s.phase])

lemma bdd (v) : T.d (X v) ≼ 1 := by
  rtrop [q.curve_st D s.z_tiny r (x r G.m 0) (x r G.m v),s.xt v]

omit s in
private lemma resmono (g : Scale) {a b : ℝˢ} (h : a ≤ b)
    (ha : g.Mod a := by rtrop) (hb : g.Mod b := by rtrop) :
    g.res a ≤ g.res b := by rtrop

lemma gain :
    g.ofReal G.g * (g.res z ^ 2 * g.ofReal (q.hor/q.vol)) ≤ₐ[ε⁻¹]
      g.ofReal G.m / 2 *
        (T.d (Y G.v)^2 - T.d (X G.v)^2 - (Y G.v).d (X G.v)^2) := by
  have hz := s.z_tiny
  have hy := q.curve_st D hz r (x r G.m 0) (y G.v)
  have hx := q.curve_st D hz r (x r G.m 0) (x r G.m G.v)
  have k := resmono g (q.curve_gain D G hz)
  simp (disch := rtrop) only [Scale.res_mul,Scale.res_div,Scale.res_pow,
    Scale.res_sub,Scale.res_std,Scale.res_ofNat] at k
  apply (AlmostLE.of_le k).trans
  apply AlmostLE.mul_left_nonneg
  · trop [s.yt G.v,s.xt G.v,s.xy G.v]
  · have h := G.hm
    shadow_part g.R at h
    trop
  · trop

lemma step : Capped ((X 0).d T / ε) (2/√q.s) := by
  rw [(X 0).d_comm]
  refine Capped.root (by positivity) ?_
  rw [div_pow]
  let p := x r G.m 0
  let a := 2 * exp (p.v-p.h)
  have a2 : a ≤ 2 := by
    have : p.v ≤ p.h := by change 0 ≤ r / G.m; cash [s.hr,G.hm]
    unfold a; linarith [exp_le_one_iff.mpr (sub_nonpos.mpr this)]
  refine Capped.refineScale (s:=ε⁻¹) (by trop [s.pos]) (by trop)
    ?_ (s.xt 0).le
  have hz := s.z_tiny
  have hs := q.s_pos
  shadow_part ℝˢ at hs
  have hp := q.curve_st D hz r p p
  have l : q.curve D r z p p ≤ std a * (z^2/std q.s) := q.curve_step ..
  have k := resmono g l
  simp (disch := rtrop) only [Scale.res_mul,Scale.res_div,Scale.res_pow,Scale.res_std] at k
  refine Capped.down ?_ (.of_le (div_le_div_of_nonneg_right k (sq_nonneg _)))
  rw [mul_div_assoc,div_right_comm, ←div_pow]
  have u := (s.z_ratio.pow 2).div (.ofReal g q.s) q.s_pos.ne'
  apply (Capped.st ((HasSt.ofReal g a).mul u)).mono
  rw [div_pow,sq_sqrt q.s_pos.le]
  cash [q.s_pos]

/-- Benchmark exported via thin rigidity. -/
def opt (G : Gear r) := r + G.m/2 * (b r * (r/G.m)^2)

lemma net (F : V.Pt) (cost : g.R)
    (probe : ∀ t ∈ Set.Icc (0:g.R) 1,
      g.ofReal (opt G) ≤ₐ[ε⁻¹]
        (1-t)*g.ofReal r + t*cost +
        g.ofReal G.m/2 * ((Y G.v).seg F t).d (X G.v)^2) :
    Capped ((g.ofReal r + g.ofReal G.m/2 * (Y 0).d (X 0)^2 -
      (cost + g.ofReal G.m/2 * F.d T ^ 2))/ε^2)
      (-(G.g * (q.hor/q.vol))) := by
  have o (v) : g.ofReal (opt G) =ₐ[ε⁻¹] g.ofReal r + g.ofReal G.m/2 * (Y v).d (X v)^2 := by
    rw [opt,← dsq_xy s.hr G.m v, cast_add, cast_mul, cast_div,
      show g.ofReal 2 = 2 by exact cast_ofNat ..]
    exact (AlmostEq.refl _).add ((s.xy v).symm.mul_left (by trop))
  have hm : 0 ≤ g.ofReal G.m := by
    have h := G.hm
    shadow_part g.R at h
    trop
  have j := probe_evi (X G.v) (Y G.v) T F (s:=ε⁻¹) (cost:=cost)
    (opt:=g.ofReal (opt G)) hm (by trop)
    (by rw [Pt.d_comm]; trop [s.bdd G.v])
    (fun t ht => (probe t ht).trans (AlmostLE.add
      (AlmostLE.add (AlmostLE.mul_left_nonneg (by trop [o G.v]) (sub_nonneg.mpr ht.2)
        (by trop [ht.1,ht.2])) (.refl _)) (.refl _)))
  have w := ((o 0).symm.le.add s.gain).trans j
  refine Capped.refineScale (s:=ε⁻¹) (x:=-(g.ofReal G.g * (g.res z ^ 2 * g.ofReal (q.hor/q.vol))))
    (by trop [s.pos]) (by trop) ?_ (by trop only [w])
  rw [neg_div,mul_div_assoc,mul_div_right_comm,←div_pow]
  apply Capped.st
  simpa using ((HasSt.ofReal g G.g).mul ((s.z_ratio.pow 2).mul
    (.ofReal g (q.hor/q.vol)))).neg
