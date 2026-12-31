module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Glint.Pulse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Runs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Streaming runs

A stream is a pulse with flash converging after a varying central unitary.
It remains a stream upon applying convergent translations, and yields
a pulse in the ambient system after realization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Glint ED Forms TimeGroup Filter _root_.Topology
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K]

/-- Cap on realized slope deviation from zero, via interval presentation. -/
def Cap (L : T.Level) (X : L.H.Bundle) (r : ℝ) : Prop :=
  ∃ (Y : B.R.NG) (M : L.H.Bundle) (f : Mor M.obj (L.wire Y).obj) (g : Mor M.obj X.obj),
    f.Monic ∧ g.Epic ∧ X.deg - 2 * M.deg = r

class Dev (L : T.Level) : Prop where
  cap (X) : ∃ r, L.Cap X r
  tr {X r} : L.Cap X r → ∀ z, L.Cap ((trM z).bundle X) (scale z * r)
  realize {X r} : L.Cap X r → |(L.realizeM.bundle X).dAbs 0| ≤ r

variable [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
  {L : T.Level} [L.CoreScores] {I : Type}

structure Stream (l : Filter I) (z : I → L.Z) (x : I → Glint L.scalarHom) (v : L.St) : Prop where
  good (i) : (x i).Good
  rank (i) : (x i).rank = 1
  integral {U W} (a : Division.Arrow U W) : ∀ᶠ i in l, (x i).Integral a
  image : Tendsto (fun i => L.stLeft (z i) (flash (x i))) l (𝓝 v)
  cost : Tendsto (fun i => (x i).cost) l (𝓝 (‖v‖^2))
  base : ∃ r : I → ℝ, (∀ i, L.Cap ((x i).D 0) (r i)) ∧ Tendsto r l (𝓝 0)
  slope (W) : Tendsto (fun i => (x i).slope W) l (𝓝 ((W.unary:ℝ)*‖v‖^2))

def HasStreams (L : T.Level) [L.CoreScores] (l : Filter I) : Prop :=
  ∃ z : I → L.Z, (∀ i w, z i * w = w * z i) ∧
    ∀ v : L.St, ∃ x, Stream l z x v

variable [L.Stable] {l : Filter I}

omit [Division] [Algebra K0 B.k] [Points.FramesAPI B.k] in
lemma tendsto_stPull
    (hc : ∀ v, Continuous (fun z => L.stPull z v))
    {v : I → L.St} {v'} (h : Tendsto v l (𝓝 v'))
    {z : I → L.Z} {z'} (hz : Tendsto z l (𝓝 z')) :
    Tendsto (fun i => L.stPull (z i) (v i)) l (𝓝 (L.stPull z' v')) := by
  refine ((hc v').tendsto z' |>.comp hz).congr_dist ?_
  simp only [Function.comp_apply, dist_eq_norm, ← map_sub, norm_stPull]
  simpa using ((continuous_scale.tendsto z' |>.comp hz).sqrt.mul
    ((tendsto_const_nhds (x := v')).sub h).norm)

omit [Division] [Algebra K0 B.k] [Points.FramesAPI B.k] in
lemma inner_stLeft (z : L.Z) (v w : L.St) :
    ⟪L.stLeft z v,L.stLeft z w⟫_ℝ = ⟪v,w⟫_ℝ := by
  have e := norm_add_sq_real (L.stLeft z v) (L.stLeft z w)
  rw [← map_add,norm_stLeft,norm_stLeft,norm_stLeft,norm_add_sq_real] at e
  linarith

namespace Stream

variable [L.Routes] [Points.HeightAPI B.k] [L.Dev]
  {z : I → L.Z} {x y : I → Glint L.scalarHom} {v w : L.St}

lemma translate [L.Zoom] (hc : ∀ v, Continuous (fun z => L.stPull z v))
    (hz : ∀ i u, z i * u = u * z i) (h : Stream l z x v)
    {g : I → L.Z} {a} (hg : Tendsto g l (𝓝 a)) :
    Stream l z (fun i => trGlint (x i) (g i)) (L.stPull a v) := by
  have hs : Tendsto (fun i => scale (g i)) l (𝓝 (scale a)) :=
    (continuous_scale.tendsto a).comp hg
  have hsquare : ‖L.stPull a v‖^2 = scale a * ‖v‖^2 := by
    rw [norm_stPull,mul_pow,Real.sq_sqrt (scale_pos _).le]
  exact {
    good i := (h.good i).map (trBeam _)
    rank i := ((x i).rank_map (trBeam _)).trans (by rw [h.rank,one_mul])
    integral a := (h.integral a).mono fun _ hi => hi.map _
    image := (tendsto_stPull hc h.image hg).congr fun i => by
      rw [flash_tr (h.good _),stPull_stLeft, stPull_stLeft, map_smul,
        ← stLeft_mul, ← stLeft_mul,hz]
    cost := by
      rw [hsquare]
      exact (hs.mul h.cost).congr fun i => ((h.good i).cost_map (trBeam _)).symm
    base := by
      obtain ⟨r,hr,ht⟩ := h.base
      exact ⟨_, fun i => Dev.tr (hr i) (g i), by simpa using hs.mul ht⟩
    slope W := by
      rw [hsquare,mul_left_comm]
      exact (hs.mul (h.slope W)).congr fun i => by
        simpa using! ((h.good i).slope_map (trBeam (g i)) W).symm
  }

variable [Signal.Prices (ambientScalar B)]

omit [L.Dev] in
lemma cross (h : Stream l z x v) (k : Stream l z y w) :
    Tendsto (fun i => (realizeGlint (x i)).cross (realizeGlint (y i)).toBrief)
      l (𝓝 ⟪v,w⟫_ℝ) := by
  refine (h.image.inner k.image).congr (fun i => ?_)
  rw [inner_stLeft,flash,flash,Level.image, Level.image,
    L.route_echo.inner (h.good i).brief (k.good i).brief]
  exact ((h.good i).brief.cross_map (k.good i).brief L.realizeT L.realizeBeam _ _
    |>.trans (one_mul _)).symm

lemma pulse (h : Stream l z x v) :
    Pulse l (fun i => realizeGlint (x i)) (‖v‖^2) where
  good i := (h.good i).map L.realizeBeam
  rank i := ((x i).rank_map L.realizeBeam).trans (by rw [h.rank,one_mul])
  integral a := (h.integral a).mono fun _ hi => hi.map _
  cost := h.cost.congr fun i => by simpa using! ((h.good i).cost_map L.realizeBeam).symm
  self := by simpa only [real_inner_self_eq_norm_sq] using h.cross h
  base := by
    obtain ⟨r,hr,ht⟩ := h.base
    exact squeeze_zero_norm (fun i => Dev.realize (hr i)) ht
  deg W := (h.slope W).congr fun i => by
    change _ = (L.realizeM.bundle ((x i).D W)).deg
    rw [L.realizeBeam.bundle_deg,mul_zero,zero_mul, add_zero,one_mul,one_mul,(h.good i).deg,h.rank,mul_one]

end Stream


abbrev current : Filter (ℕ × ℕ) := atTop.curry atTop

private def boost {G : Type} [Group G] (k : ℕ) : TimeGroup G :=
  (Multiplicative.ofAdd (Real.log ((k.factorial:ℝ)^2)⁻¹),1)

section
omit [Division]

private lemma scale_boost {G : Type} [Group G] (k : ℕ) :
    scale (boost k : TimeGroup G) = ((k.factorial:ℝ)^2)⁻¹ := by
  have hp : 0 < (k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
  exact Real.exp_log (by positivity)

private lemma central {G : Type} [Group G] (k : ℕ) (w : TimeGroup G) :
    boost k * w = w * boost k :=
  Prod.ext (mul_comm ..) ((one_mul w.2).trans (mul_one _).symm)


private lemma boost_decay {G : Type} [Group G] (f : ℕ → ℝ) :
    Tendsto (fun i : ℕ × ℕ => scale (boost i.2 : TimeGroup G)*f i.1) current (𝓝 0) := by
  have th : Tendsto (fun n => scale (boost n : TimeGroup G)) atTop (𝓝 0) := by
    have ht : Tendsto Nat.factorial atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.self_le_factorial i) tendsto_id
    simp_rw [scale_boost]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide)).comp
      (tendsto_natCast_atTop_atTop.comp ht))
  exact Tendsto.curry (f := fun i n => scale (boost n : TimeGroup G)*f i)
    (Eventually.of_forall (fun i => by simpa using th.mul_const (f i)))

end

variable [L.Routes] [Points.HeightAPI B.k] [L.Dev] [L.Zoom]

theorem hasStreams (hr : L.HasRuns) (hd : L.DenseBrief)
    (l : Filter (ℕ × ℕ)) (hl : l ≤ current) : L.HasStreams l := by
  refine ⟨fun i => boost i.2, fun i => central i.2, fun v => ?_⟩
  let δ (i : ℕ) := 1/((i:ℝ)+1)
  have hp (i) : 0 < δ i := by unfold δ; positivity
  choose x hx rank near sq using fun i => hd v (hp i)
  choose g run using fun i => hr (hx i) (hp i)
  let y (p : ℕ × ℕ) := trGlint (g p.1 p.2) (boost p.2)
  have good (p) : (y p).Good := ((run p.1).good _).map (trBeam _)
  have rankY (p) : (y p).rank = 1 :=
    (Glint.rank_map _ (trBeam _)).trans (by rw [one_mul,(run _).rank,rank])
  have int {V W} (a : Division.Arrow V W) : ∀ᶠ p in l, (y p).Integral a :=
    hl (eventually_curry_iff.mpr (Eventually.of_forall
      (fun i => ((run i).integral a).mono fun _ h => h.map _)))
  have nf : Tendsto Prod.fst l atTop :=
    (show Tendsto Prod.fst current atTop from
      fun s h => eventually_curry_iff.mpr
        ((show ∀ᶠ i in atTop, i ∈ s from h).mono fun _ hi => Eventually.of_forall (fun _ => hi))
    ).mono_left hl
  have td : Tendsto (fun p => δ p.1) l (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp nf
  have vi : Tendsto (fun p => image (x p.1)) l (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun _ => (near _).le) td
  have fp (i : ℕ) : 0 < (i.factorial:ℝ) := by exact_mod_cast i.factorial_pos
  have fly : Tendsto (fun p => L.stLeft (boost p.2) (flash (y p))) l (𝓝 v) :=
    vi.congr (fun p => by
      dsimp only [y]
      rw [flash_tr ((run _).good _), (run _).flash_eq, stPull_stLeft, map_smul,
        ← stLeft_mul,mul_inv_cancel,stLeft_one, smul_smul, scale_boost, Real.sqrt_inv,
        Real.sqrt_sq (fp _).le, Complex.ofReal_inv,Complex.ofReal_natCast,
        inv_mul_cancel₀ (by exact_mod_cast p.2.factorial_pos.ne'),one_smul])
  have cy (p) : (y p).cost = (x p.1).cost :=
    (((run _).good _).cost_map (trBeam _)).trans (by
      rw [scale_boost,(run _).cost,inv_mul_cancel_left₀ (pow_ne_zero _ (fp _).ne')])
  have tc : Tendsto (fun p => (y p).cost) l (𝓝 (‖v‖^2)) := by
    have hi := vi.norm.pow 2
    have hu := hi.add td
    rw [add_zero] at hu
    simp only [cy]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hi hu (fun _ => norm_image_sq_le (hx _))
      (fun _ => sub_le_iff_le_add'.mp (sq _).le)
  choose r hr using fun i => Dev.cap (L := L) ((g i 0).D 0)
  refine ⟨y,good,rankY,int,fly,tc,
    ⟨_,?_,(boost_decay (G := L.K) r).mono_left hl⟩,?_⟩
  · intro p
    exact Dev.tr (by rw [(run _).base]; exact hr _) _
  intro W
  let err (p) := (y p).slope W - (y p).slope 0 - (W.unary:ℝ)*(y p).cost
  have bound : ∀ᶠ p in l, |err p| ≤ |(W.unary:ℝ)| * δ p.1 := by
    refine hl (eventually_curry_iff.mpr (Eventually.of_forall (fun i => ?_)))
    filter_upwards [(run i).slope W] with n hn
    let s := scale (boost n : L.Z)
    have b := trBeam (boost n : L.Z)
    have eq : err (i,n) =
        s * ((g i n).slope W - (g i n).slope 0 - (W.unary:ℝ)*(g i n).cost) := by
      dsimp only [err,y,s]
      have gg := (run i).good n
      erw [gg.slope_map b,gg.slope_map b,gg.cost_map b]
      ring
    have pos : 0 < s := scale_pos _
    rw [eq,abs_mul,abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left hn pos.le).trans_eq
      (by rw [mul_assoc]; unfold s; rw [scale_boost,inv_mul_cancel_left₀
        (pow_ne_zero _ (fp _).ne')])
  have te : Tendsto err l (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using bound)
      (by simpa using td.const_mul |(W.unary:ℝ)|)
  have ts : Tendsto (fun p => (y p).slope 0) l (𝓝 0) := by
    refine ((boost_decay (G := L.K) (fun i => ((g i 0).D 0).deg)).mono_left hl).congr ?_
    intro p
    symm
    refine (((run _).good _).slope_map (trBeam _) _).trans ?_
    rw [add_zero,Glint.slope,(run _).base,(run _).rank,rank,div_one]
  have t := (te.add (tc.const_mul (W.unary:ℝ))).add ts
  rw [zero_add,add_zero] at t
  exact t.congr (fun p => by dsimp only [err]; ring)
