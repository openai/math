/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Pack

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


section
variable (d q)

lemma wind_eq (l) : wind d q l = Prism.color d q l * Prism.jitterU l := by standardize; rfl

lemma wind_abs (l) : |wind d q l| ≤ 1 := by
  rw [wind_eq]
  cash [Prism.color_sign d q l, Prism.u_abs l]

lemma band_eq (u v) (l) : band d q u v l = std u + std v * wind d q l := by standardize; rfl

lemma band_abs (u v) (l) : |band d q u v l| ≤ std (|u|+|v|) := by
  rw [band_eq]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  xrtrop +cash [wind_abs d q l]

lemma band_print (u v) (large : QS 400000 < G) : Printable G (band d q u v) := by
  constructor
  · refine (Prism.tones_le _ (iid lane) ?_).trans (by rtrop)
    intro i j h k
    rw [iid_apply,iid_apply] at h k
    rw [band_eq,band_eq,wind_eq,wind_eq,h,Prism.color_eq,Prism.color_eq,k]
  · intro l; rtrop [band_abs d q u v l]

/-- Band in residue. -/
def mix (G : Scale) (u v : ℝ) (l : lane) : G.R :=
  G.ofReal u + G.ofReal v * G.res (wind d q l)

lemma mix_eq (u v) (l) : G.res (band d q u v l) = mix d q G u v l := by
  rw [band_eq,mix]
  xrtrop +cash [wind_abs d q l]


/-- Average against arbitrarily large constant coefficient.
This uses the **exact** wind average. -/
lemma mix_mean (u v) (c : G.R) :
    Across (c * G.ofReal u) (fun l => c * mix d q G u v l) := by
  have l : Legal (fun i => G.res (wind d q i)) := by
    refine legal_of_approx (fun i => wind d q i) (by legal) ?_
    intro i; rtrop [wind_abs d q i]
  have m : Legal (fun i => mix d q G u v i) := by unfold mix; legal
  refine ⟨by legal, ?_⟩
  rw [ravg_mul c m]
  have r : ravg (fun i => G.res (wind d q i)) = 0 := by
    unfold ravg rexpect
    rw [reval_res (G:=G) (HDist.measure (HDist.unif lane)) (hg:=by legal)]
    · have e : ieval (wind d q) = (fun i => Prism.jitterU i * Prism.color d q i) :=
        funext fun i => by rw [wind_eq,mul_comm]
      rw [← hexpect, e, Prism.u_color_zero, Scale.res_zero]
    · intro i; trop [wind_abs d q i]
  unfold mix
  rw [ravg_add (g:=G) (I:=lane) (by legal) (by legal), ravg_const (I:=lane) (G.ofReal u),
    ravg_mul _ l, r,mul_zero,add_zero]
  exact .refl _


/-- Real lane coordinates. -/
def σ (l : lane) := sts (Prism.color d q l)
def air (l : lane) := sts (wind d q l)

lemma air_st (l) : HasSt (wind d q l) (air d q l) :=
  has_sts (by trop only [wind_abs d q l])

lemma air_abs (l) : |air d q l| ≤ 1 := by
  apply ((air_st d q l).abs.le HasSt.one).mpr
  exact AlmostLE.of_le (wind_abs d q l)

lemma mix_st (u v l) : HasSt (mix d q G u v l) (u+v*air d q l) :=
  (HasSt.ofReal G _).add ((HasSt.ofReal G _).mul (by xrtrop only [air_st d q l]))

lemma σ_st (l) : HasSt (Prism.color d q l) (σ d q l) :=
  has_sts (by trop only [Prism.color_sign d q l])

lemma σ_sign (l) : IsSign (σ d q l) := by
  rcases Prism.color_sign d q l with h|h
  · left; exact (σ_st d q l).unique (by rw [h]; exact HasSt.one)
  · right; exact (σ_st d q l).unique (by rw [h]; exact HasSt.one.neg)

lemma σ_rank (rank : d.rank) (l) : σ d q l = 1 :=
  (σ_st d q l).unique (by rw [Prism.color_eq,ite_eq_left rank]; exact HasSt.one)

lemma jitter_st (l) : HasSt (Prism.jitterU l) (σ d q l * air d q l) := by
  have h := (σ_st d q l).mul (air_st d q l)
  convert h using 1
  rw [wind_eq]
  cash [Prism.color_sign d q l]


lemma tempo_fin (h : ε ≼ 1) : tempo d ε ≼ 1 := by unfold tempo; trop

/-- Lane-wise phase parameter. -/
def timing (j : ℕ) (k : ℝ) (i : Bin) (l : lane) : ℝˢ :=
  Prism.color d q l * (std k - (std (riff j i) + std d.η * wind d q l))

lemma timing_st (j k i l) :
    HasSt (timing d q j k i l)
      (σ d q l * (k - (riff j i + d.η * air d q l))) :=
  (σ_st d q l).mul ((HasSt.of_std _).sub
    ((HasSt.of_std _).add ((HasSt.of_std _).mul (air_st d q l))))

lemma cue_eq (j k i l) : cue d q ε j k i l = tempo d ε * timing d q j k i l := by
  unfold timing
  standardize; rfl

lemma cue_fin (h : ε ≼ 1) (j k i l) : cue d q ε j k i l ≼ 1 := by
  rw [cue_eq]
  trop only [tempo_fin d h, (timing_st d q j k i l).bdd]

end

namespace Play
variable (p : Play d q ε V)

/-- run in a lane at scalar parameter. -/
def turn (_p : Play d q ε V) (s : Spin V) (u : ℝˢ) : V.Flag :=
  s.run (iconst lane (tempo d ε * u))


/-- Cue motion. -/
def swivel (_p : Play d q ε V) (s : Spin V) (j : ℕ) (k : ℝ) (i : Bin) : V.Flag :=
  s.run (cue d q ε j k i)

/-- Band stripe. -/
def line (u v : ℝ) : V.Flag := p.b.stripe (band d q u v)

/-- Spins on the floor. -/
def Live (s : Spin V) := s = p.y ∨ s = p.x

end Play

namespace Fit
variable (hp : Fit p z K)
include hp

lemma ramp : Shows p z p.P (fun _ => p.P.unitPt) := hp.pack.wrap.parcel

lemma stacked : Stacks z p.b := hp.ramp.parcel.toStacks

lemma stripe {g : Paint lane} (print : Printable G g) (r : ℝ) (bd : ∀ l, |g l| ≤ std r) :
    Shows p z (p.b.stripe g) (fun l => V.unitView.const (G.res (g l))) :=
  hp.stacked.parcel_stripe print bd (by trop) (by rtrop)

lemma line (u v) : Shows p z (p.line u v) (fun l => V.unitView.const (mix d q G u v l)) := by
  simp_rw [← mix_eq]
  exact hp.stripe (band_print d q u v hp.large) _ (band_abs d q u v)

lemma step (u v r) :
    Shows p z (p.step u v r) (fun l =>
      V.unitView.const (mix d q G u v l) + G.ofReal r • p.P.unitPt) :=
  (hp.line u v).add (hp.ramp.scale r)

lemma const (r : ℝ) :
    Shows p z (V.const (std r)) (fun _ => V.unitView.const (G.ofReal r)) := by
  rw [Shows, HX.Obj.Flag.unitPt_const, Scale.res_std]
  exact .const hp.stacked (by trop)


lemma jog_P : Jog p.P 0 (1/2) :=
  .zero_box (by norm_num) (by
    rw [show std (1/2:ℝ) = 1/2 by standardize; rfl]
    exact hp.pack.box)

lemma jog_line (u v) : Jog (p.line u v) 0 (|u|+|v|) :=
  .zero_box (by positivity)
    ((hp.stacked.covers.stripe (band_print d q u v hp.large)).box
      hp.stacked.covers (band_abs d q u v))

variable {s : Spin V} (live : p.Live s)
include live

lemma spin : s.Packs p.b p.P z := by
  rcases live with rfl|rfl
  · exact hp.pack.y
  · exact hp.pack.x

lemma base : Shows p z s.base (fun _ => s.base.unitPt) := (hp.spin live).wrap.parcel

lemma turn_zero : p.turn s 0 = s.base := by
  rw [Play.turn,mul_zero,(hp.spin live).at_zero]


lemma turn {u} (hu : u ≼ 1) : Shows p z (p.turn s u) (fun _ => (p.turn s u).unitPt) := by
  have h := (hp.spin live).parcel (iconst lane (tempo d ε * u))
    (fun i => by rw [iconst_apply]; trop only [tempo_fin d hp.small,hu])
  simp only [iconst_apply] at h
  exact h

lemma turn_trace {u} (hu : u ≼ 1) : (p.turn s u).ntr = s.base.ntr :=
  (hp.spin live).trace _ (by trop only [tempo_fin d hp.small,hu])

lemma turn_neutral {u} (hu : u ≼ 1) : p.P.npair (p.turn s u) ≺ 1 :=
  (hp.spin live).neutral _ (by trop only [tempo_fin d hp.small,hu])

lemma run (g : Paint lane) (u : lane → ℝˢ)
    (hu : ∀ l, u l ≼ 1) (e : ∀ l, g l = tempo d ε * u l) :
    Shows p z (s.run g) (fun l => (p.turn s (u l)).unitPt) := by
  simp_rw [Play.turn, ← e]
  exact (hp.spin live).parcel g (fun i => by rw [e]; trop only [tempo_fin d hp.small,hu i])

lemma swivel (j k i) :
    Shows p z (p.swivel s j k i)
      (fun l => (p.turn s (timing d q j k i l)).unitPt) :=
  hp.run live _ _ (fun l => (timing_st d q j k i l).bdd) (cue_eq d q j k i)


lemma pose (j k A r i) :
    Shows p z (p.pose j k s A r i) (fun l =>
      ((p.turn s (timing d q j k i l)).unitPt.shift
        (mix d q G (q.δ d * A.b i) (q.δ d * A.m i) l))
        + G.ofReal (q.δ d * r) • p.P.unitPt) :=
  ((hp.swivel live j k i).add (hp.line _ _)).add (hp.ramp.scale _)

omit live

lemma line_zero : p.line 0 0 = 0 := by
  rw [Play.line, ← show V.const 0 = 0 by simp]
  refine (hp.stacked.covers.stripe (band_print d q 0 0 hp.large)).eq ?_
  rw [show band d q 0 0 = iconst lane 0 by standardize; simp]
  exact hp.stacked.covers.stripe_const


include live

lemma swivel_neutral (j k i) : p.P.npair (p.swivel s j k i) ≺ 1 :=
  (hp.ramp.pair (hp.swivel live j k i)).tiny fun l =>
    hp.turn_neutral live (timing_st d q j k i l).bdd

lemma swivel_step (u v r j k i) :
    (p.step u v r).npair (p.swivel s j k i) =ₐ[2] s.base.ntr * G.ofReal u := by
  refine ((hp.step u v r).pair (hp.swivel live j k i)).cmp
    (mix_mean d q u v s.base.ntr) ?_
  intro l
  rw [Arena.Pt.add_comm_pt, ← Arena.Pt.shift, Arena.Pt.shift_pair,
    Arena.Pt.smul_pair]
  have b := (timing_st d q j k i l).bdd
  rw [← HX.Obj.Flag.ntr_def,hp.turn_trace live b,mul_comm _ s.base.ntr]
  trop only [hp.turn_neutral live b]

lemma swivel_line (v j k i) : (p.line 0 v).npair (p.swivel s j k i) ≺ 1 := by
  have h := hp.swivel_step live 0 v 0 j k i
  rw [show p.step 0 v 0 = p.line 0 v by simp [Play.step, Play.line]] at h
  rw [show G.ofReal 0 = 0 by xrtrop +cash,mul_zero] at h
  trop only [h]

end Fit

def blank : Card := ⟨fun _ => 0, fun _ => 0⟩

lemma blank_sorted (D : Dir) : blank.Sorted D 0 := by
  constructor <;> simp [blank]

lemma Fit.blank_pose (hp : Fit p z K) (j k s i) :
    p.pose j k s blank 0 i = p.swivel s j k i := by
  have e := hp.line_zero
  unfold Play.line at e
  simp [Play.pose,Play.applyStep,blank,e,Play.swivel]
