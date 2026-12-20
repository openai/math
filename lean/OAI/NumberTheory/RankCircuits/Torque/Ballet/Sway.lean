/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Label

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


open Velo Window
open Prism (halfWidth murmur lip)

lemma signed_clip (s a x : ℝ) : clip (|s| * a) (s*x) = s * clip a x := by
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h,clip_scale h]
  · rw [abs_of_nonpos h,show s*x=-(-s*x) by ring,clip_neg,clip_scale (neg_nonneg.mpr h)]
    ring

@[internal] def spanAsk (d : Recipe) (q : Strip) (ε : ℝˢ) (c : ℝ) : Paint lane :=
  ★[t := tempo d ε, s := Prism.color d q](fun i => t * (2*c*s i))

namespace Play
variable (p : Play d q ε V)

def sweep (c : ℝ) :=
  let w := |c| * halfWidth d q
  let V := p.y.run (spanAsk d q ε c)
  (V ⊔ p.y.base.shift (std (-w))) ⊓ p.y.base.shift (std w)

def eddy (c : ℝ) :=
  let W := p.y.run (murmur d ε)
  let edge (f) := p.y.base + (p.b.stripe f).scale (std |c|)
  (W ⊔ edge (-lip d q)) ⊓ edge (lip d q)

/-- Pre-ramp endpoint. c=-1 for vote; k for storage after k rounds. -/
def sway (c : ℝ) := (p.sweep c).seg (p.eddy c) (std (1/2:ℝ))


lemma vote_sway (j) :
    p.vote j = p.sway (-1) + p.P.scale (std (Prism.rampAmt d q j)) := by
  have e : spanAsk d q ε (-1) = Prism.ask d q ε := by
    standardize; simp
  have id (u : Paint lane) : icomp u (iid lane) = u := by standardize; rfl
  simp [vote,Prism.vote,Prism.spinVote,id,sway,sweep,eddy,e,
    show ∀ x : ℝ, std (-x) = -std x by intro;standardize;rfl,
    show std (2⁻¹:ℝ) = 2⁻¹ by standardize;rfl]

end Play

namespace Fit
variable (hp : Fit p z K)

def Script (X : V.Flag) (f : lane → Velo.Label) :=
  ∃ L, Shows p z X L ∧ ∀ l, hp.Draw (f l) (L l)

lemma blank : hp.Script p.y.base (fun _ _ => 0) :=
  ⟨_, hp.base p.live_y, fun _ => hp.draw_zero⟩

namespace Script
variable {hp} {X Y : V.Flag} {f g : lane → Velo.Label}
variable (x : hp.Script X f)
include x

lemma congr (e : ∀ l v, f l v = g l v) : hp.Script X g :=
  (show f=g by ext; exact e _ _) ▸ x

lemma shift (c : ℝ) : hp.Script (X.shift (std c)) (fun l v => f l v + c) :=
  let ⟨_,s,h⟩ := x
  ⟨_,s.shift c,fun l => (h l).shift (HasSt.ofReal G c)⟩


lemma clamp {w : lane → ℝ} (nn : ∀ l, 0 ≤ w l)
    {L U} (lo : hp.Script L (fun l _ => - w l)) (hi : hp.Script U (fun l _ => w l)) :
    hp.Script ((X⊔L)⊓U) (fun l v => clip (w l) (f l v)) :=
  let ⟨_,sx,a⟩ := x
  let ⟨_,sl,b⟩ := lo
  let ⟨_,su,c⟩ := hi
  ⟨_, (sx.sup sl).inf su, fun l =>
    (((a l).sup (b l)).inf (c l)).congr fun v => by
      beta_reduce
      rw [clip_eq_min_max (nn l), min_comm,max_comm]⟩

lemma mid (y : hp.Script Y g) : hp.Script (X.seg Y (std (1/2:ℝ)))
    (fun l v => (1-1/2)*f l v + (1/2)*g l v) :=
  let ⟨_,sx,a⟩ := x
  let ⟨_,sy,b⟩ := y
  ⟨_, sx.seg sy _, fun l => (a l).seg (b l) half⟩

end Script

lemma script_run (f : Paint lane) (t : lane → ℝˢ) (τ : lane → ℝ)
    (eq : ∀ l, f l = tempo d ε * t l) (st : ∀ l, HasSt (t l) (τ l)) :
    hp.Script (p.y.run f) (fun l v => q.δ d * τ l * v.1) :=
  ⟨_, hp.run p.live_y f t (fun l => (st l).bdd) eq,
    fun l => hp.draw_line (st l)⟩


lemma script_shift (c : ℝ) :
    hp.Script (p.y.base.shift (std c)) (fun _ _ => c) :=
  (hp.blank.shift c).congr fun _ _ => zero_add _

lemma width : halfWidth d q = q.δ d * (2*q.C) := rfl

lemma script_sweep (c) : hp.Script (p.sweep c)
    (fun l v => (q.δ d * 2 * c) * clip q.C (σ d q l * v.1)) := by
  have motion := hp.script_run (spanAsk d q ε c)
    (fun l => std (2*c) * Prism.color d q l) (fun l => 2*c * σ d q l)
    (by intro; standardize; rfl)
    (fun l => (HasSt.of_std _).mul (σ_st d q l))
  refine (motion.clamp (w:=fun _ => |c| * halfWidth d q)
    (fun _ => mul_nonneg (abs_nonneg _) (Prism.half_pos ..).le)
    (hp.script_shift _) (hp.script_shift _)).congr fun l v => ?_
  rw [← signed_clip,width,abs_mul (q.δ d * 2),abs_of_pos
    (mul_pos (q.δ_pos d) (by norm_num : (0:ℝ)<2))]
  ring_nf


lemma script_edge (f : Paint lane) (print : Printable G f)
    (bd : ∀ l, |f l| ≤ std (halfWidth d q))
    {F : lane → ℝ} (st : ∀ l, HasSt (f l) (F l)) (c : ℝ) :
    hp.Script (p.y.base + (p.b.stripe f).scale (std |c|)) (fun l _ => |c| * F l) := by
  refine ⟨_, (hp.base p.live_y).add ((hp.stripe print _ bd).scale _), fun l => ?_⟩
  have e : G.ofReal |c| • V.unitView.const (G.res (f l)) =
      V.unitView.const (G.ofReal |c| * G.res (f l)) := by
    flat p.y.base.unitPt
    rw [max_eq_left (by xrtrop +cash)]
  rw [e]
  exact (hp.draw_zero.shift ((HasSt.ofReal G _).mul
    (show HasSt (G.res (f l)) (F l) by xrtrop only [st l]))).congr fun _ => zero_add _

lemma lip_st (l) :
    HasSt (lip d q l) (halfWidth d q * |air d q l|) := by
  rw [Prism.lip_eq]
  have s := (jitter_st d q l).abs
  rw [abs_mul,(σ_sign d q l).abs,one_mul] at s
  exact (HasSt.of_std _).mul s


lemma script_eddy (c) : hp.Script (p.eddy c)
    (fun l v => (-(q.δ d * 2 * air d q l)) *
      clip (|c| * q.C) (d.η * (σ d q l * v.1))) := by
  have motion := hp.script_run (murmur d ε)
    (fun l => -2 * std d.η * Prism.jitterU l)
    (fun l => -2 * d.η * (σ d q l * air d q l))
    (Prism.murmur_eq d ε)
    (fun l => (((HasSt.ofNat _).neg).mul (HasSt.of_std _)).mul (jitter_st d q l))
  have print := Prism.lip_printable d q (iid lane) hp.large
  rw [show icomp (lip d q) (iid lane) = lip d q by standardize; rfl] at print
  have neg l : (-lip d q) l = -lip d q l := by standardize; rfl
  have bd l : |lip d q l| ≤ std (halfWidth d q) := by cash [Prism.lip_bounds d q l]
  have lo := hp.script_edge _ print.2 (fun l => by rw [neg,abs_neg]; exact bd _)
    (F:=fun l => -(halfWidth d q * |air d q l|))
    (fun l => by rw [neg]; exact (lip_st _).neg) c
  refine (motion.clamp (fun l => by have := Prism.half_pos d q; positivity)
    (lo.congr (fun _ _ => mul_neg _ _))
    (hp.script_edge _ print.1 bd lip_st c)).congr fun l v => ?_
  rw [← signed_clip,width,abs_neg,abs_mul (q.δ d * 2),
    abs_of_pos (mul_pos (q.δ_pos d) (by norm_num : (0:ℝ)<2))]
  ring_nf


lemma script_sway (c) : hp.Script (p.sway c)
    (fun l v => q.δ d * (c * clip q.C (σ d q l * v.1) -
      air d q l * clip (|c| * q.C) (d.η * (σ d q l * v.1)))) :=
  ((hp.script_sweep c).mid (hp.script_eddy c)).congr fun _ _ => by ring

lemma Script.label {hp : Fit p z K} {X : V.Flag} {f : lane → Velo.Label}
    (x : hp.Script X f) {j a c g i} (nn : 0 ≤ a) (amp : c = q.δ d * a)
    (eq : ∀ l v, f l v = content d q j g i l v) :
    hp.Labelled j a g i (X + p.P.scale (std c)) := by
  subst c
  obtain ⟨_,sx,s⟩ := x.congr eq
  exact ⟨_,sx.add (hp.ramp.scale _), fun l => (s l).read nn⟩

end Fit
