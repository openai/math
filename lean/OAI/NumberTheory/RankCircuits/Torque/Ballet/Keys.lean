/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Spots
public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Prices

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


namespace Play
variable (p : Play d q ε V)

/-- Preload gate: main ramp only. -/
def prime (r : d.Run) : (V ×ₕ V).Flag := ((p.M (nr r)).move p.P).prod 0

lemma preload (S : ℕ → V.Flag) (r : d.Run) :
    p.opening S r = (p.center (some r)).prod (p.store S r.val) +
      (p.prime r).scale (std (Prism.rampAmt d q r.val)) := by
  simp [opening,lead,prime,center,no,nr,HX.Obj.Flag.scale_prod,HX.Obj.Flag.add_prod]

lemma dip_prod (j s t h) :
    p.dip j s t h = (V.const (std (q.δ d * (s*(t+2*h))))).prod 0 := by
  simp [dip,duet,couple,bump]

lemma dip_cancel (j s t h) (X Y : V.Flag) :
    X.prod Y + p.dip j s t h + p.dip j (-s) t h = X.prod Y := by
  simp [dip_prod,show ∀ x : ℝ, std (-x) = -std x by intro;standardize;rfl,HX.Obj.Flag.add_prod]

end Play


lemma Jog.const (V : C.Obj) (u : ℝ) : Jog (V.const (std u)) 0 |u| := by
  refine Jog.zero_box (abs_nonneg _) ((HX.Obj.Flag.within_iff _ _ _).mpr
    ⟨HX.Obj.Flag.const_mono ?_, HX.Obj.Flag.const_mono ?_⟩) <;> xrtrop +cash

lemma Jog.move₀ {X : V.Flag} {r} (h : Jog X 0 r) (u : V.Aut) :
    Jog (u.move X) 0 r := by simpa using h.move u

lemma Play.dip_jog (p : Play d q ε V) (j s t h) :
    Jog (p.dip j s t h) 0 |q.δ d * (s*(t+2*h))| := by
  rw [dip_prod, ← HX.Obj.Flag.prod_zero]
  exact (Jog.const ..).prod ((Jog.refl _).mono (abs_nonneg _))

lemma Play.dip_small (p : Play d q ε V) (j) {s t h} (hs : IsSign s)
    (tn : 0 ≤ t) (hn : 0 ≤ h) (le : t+h ≤ q.C) :
    Jog (p.dip j s t h) 0 (2*(q.δ d * q.C)) :=
  (p.dip_jog ..).mono (by
    rw [abs_mul,abs_mul,hs.abs,one_mul,abs_of_pos (q.δ_pos d),mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by cash) (q.δ_pos d).le)

lemma Play.Gate.jog {j W} (gw : p.Gate j W) : Jog W 0 4 :=
  .zero_box (by norm_num) (by rw [show std (4:ℝ) = 4 by standardize; norm_num]; exact gw.box)

namespace Fit
variable (hp : Fit p z K)
include hp

lemma prime_jog (r : d.Run) : Jog (p.prime r) 0 (1/2) := by
  rw [Play.prime, ← HX.Obj.Flag.prod_zero]
  exact (hp.jog_P.move₀ _).prod ((Jog.refl _).mono (by norm_num))


lemma shake_jog (j s) : Jog (p.shake j s) 0 |s| :=
  p.duet_jog₀ _ fun _ => by simpa using hp.jog_line 0 s

end Fit

def Working (p : Play d q ε V) (a : w.Bundle V V') (K : ℝ) (r : d.Run) :=
  Key (a ×ᵥ a) ε (p.spot r p.y) (p.spot r p.x) (K*q.premium d)

namespace Laws
variable (h : Laws p a m K z)
include h

lemma gate (r : d.Run) : ∃ W, p.Gate (nr r) W ∧ Working p a K r W :=
  let ⟨W,gw,cost⟩ := h.quota.gate (nr r) (Nat.succ_pos _) r.isLt
  ⟨W,gw,gw.jog,cost,h.fit.centered gw⟩

variable [C.Compact] [w.Graded]

lemma prime (r : d.Run) : Working p a K r (p.prime r) := by
  rw [Working,Play.prime,Play.spot_prod,Play.spot_prod]
  refine Key.pair h.floor
    ⟨?_, h.quota.ramp _ (Nat.succ_pos _) r.isLt, ?_⟩
    (.zero (mul_nonneg h.fit.pos.le (q.premium_pos d).le))
  · exact (h.fit.jog_P.move₀ _).mono (by norm_num)
  · rw [Play.pin,Play.pin,reg,move_pair,move_pair]
    trop only [h.fit.swivel_neutral p.live_y (nr r) (nr r) .main,
      h.fit.swivel_neutral p.live_x (nr r) (nr r) .main]


lemma shake (r : d.Run) (s) (hs : IsSign s) :
    Working p a K r (p.shake (nr r) s) := by
  have bin (i) : Key a ε (p.pin r p.y i) (p.pin r p.x i) (K*q.premium d)
      ((p.M (reg (nr r) i)).move (p.line 0 s)) := by
    have b : reg (nr r) i ≤ d.N := by cases i; exact r.isLt; exact Nat.zero_le _
    refine ⟨?_, h.quota.jitter _ _ b hs, ?_⟩
    · exact ((h.fit.jog_line 0 s).move₀ _).mono (by rw [hs.abs]; norm_num)
    · rw [Play.pin,Play.pin,move_pair,move_pair]
      trop only [h.fit.swivel_line p.live_y s (nr r) (nr r) i,
        h.fit.swivel_line p.live_x s (nr r) (nr r) i]
  exact Key.pair h.floor (bin _) (bin _)

lemma dip_cancel (r : d.Run) (s t k : ℝ) :
    fee (a ×ᵥ a) ε (p.dip (nr r) s t k) +
      fee (a ×ᵥ a) ε (p.dip (nr r) (-s) t k) ≺ 1 := by
  simp only [Play.dip_prod,neg_mul,mul_neg]
  let u := q.δ d * (s * (t+2*k))
  have f (r : ℝ) := h.floor.fee_prod a (X:=V.const (std r))
    (HX.Obj.Flag.fits_const (a:=std r) (by trop)) HX.Obj.Flag.fits_zero
  trop only [f u,f (-u),Floor.fee_cancel (ε:=ε) a u, Floor.fee_zero (ε:=ε) a]

end Laws
