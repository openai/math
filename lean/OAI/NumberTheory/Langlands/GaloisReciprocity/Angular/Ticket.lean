module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Warm
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Cheap approximations after leaf rotation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


variable {A : Alphabet} {R : ℝ}

/-- Cheap proxy. Unit n allows a few finalizations and summing costs. -/
def Ticket (s : Side) (R n : ℝ) (x : (F.slot (f.X s b)).Flag A) : Prop :=
  Proxy (F.fee _) x (n * (R/1000)) (n * (b.vol s * c.rate b R^3000))
    (n * (c.M ^ 3000 / R))

variable {x y : (F.slot (f.X s b)).Flag A}

namespace Ticket
variable {m n : ℝ}
lemma run (h : Ticket s R n x) {B} (p : Port A B) :
    Ticket s R n ((F.slot _).run p x) := Proxy.run h p

lemma add (hx : Ticket s R n x) (hy : Ticket s R m y) :
    Ticket s R (n+m) (x+y) := by
  unfold Ticket
  rw [add_mul, add_mul, add_mul]
  exact Proxy.add hx hy

variable (v : Venue F C f b) (hr : Radius c R)
include v hr

lemma target {ε : ℝ} (hx : Ticket s R n x)
    (hn : n ≤ 10) (he : 0 ≤ ε)
    (hd : dist y x ≤ c.M^5000 * ε) : f.Target F s b ε R y :=
  (Proxy.transfer hx hd).mono
    ((mul_le_mul_of_nonneg_right hn (by tropical [hr.pos])).trans (by tropical [hr.pos]))
    (by tropical [v.cash s hr, hn]) (by tropical [hn,he,v.big.start,hr.pos])

lemma exact_target (hx : Ticket s R n x) (hn : n ≤ 10) :
    f.Target F s b 0 R x :=
  hx.target v hr hn le_rfl (by simp)

lemma of_warm (hx : Warm s R (c.M^500) x)
    (hd : dist y x ≤ R⁻¹) : Ticket s R 1 y := by
  obtain ⟨z,hz,dz⟩ := hx
  refine (((hz.proxy (show 0 < R/1000 by tropical [hr.pos])).transfer dz).transfer hd).mono
    (by simp) ?_ ?_
  · tropical [v.cash s hr]
  · tropical unfold [Tempo.depth, Tempo.z] [v.big.stock, hr.pos, hr.upper]

lemma play {D : ℝ} {x : S.Flag A} (hx : Tail x D) (hD : D ≤ c.M^500) :
    Ticket s R 1 ((F.slot (f.X s b)).play x) :=
  of_warm v hr (Warm.play v hr (hx.mono hD) (by tropical [v.big.start])) (by
    rw [dist_self]; exact inv_nonneg.mpr hr.pos.le)

/-- Lifting a fast leaf match to cheapness. Here
* x is the assembled flag obtained by adding paid activations etc.,
* x₀ is a gated reference very close in mist (obtained via lens comparisons),
* y is the leaf-permuted target, itself a pixelwise rotation of some warm y₀.
Actual final target z can subsume a winding removal. -/
lemma of_leaf {p : c.Plan} {w : f.Paint p}
    (hl : w.Leaf F s b)
    (hx : Warm s R (c.M^500) x)
    (hy : ∃ y₀ g, Warm s R (c.M^500) y₀ ∧ y = (f.pix s b).rotate g y₀)
    (x₀ : (F.slot (f.X s b)).Flag A) (hd : mist x x₀ ≤ c.z (-3000))
    (g : (Vec c.r → Vec c.r) → Equiv.Perm A)
    (rot : ∀ i U, Rotates p.n U (w.model s b i) (f.v s b i) →
      ∀ (a : Shape K) (ha : a.Mask ((f.pix s b).shape i)),
      let q := F.res (ha.trans ((f.pix s b).partition.mask i))
      mist (q.flag (rename (g U) x₀)) (q.flag y) ≤ c.z (-2000))
    {z} (hz : dist z y ≤ R⁻¹) : Ticket s R 1 z := by
  obtain ⟨u,hu,dx⟩ := hx
  let r := R/1000
  have rp : 0 < r := by tropical [hr.pos]
  have hx₀ : mist u x₀ ≤ c.z (-2000) := by
    apply (mist_triangle _ x _).trans
    rw [mist_comm u]
    tropical unfold [Tempo.depth, Tempo.z] [hd, v.big.stock, (mist_le_dist ..).trans dx]
  obtain ⟨y',hy',dy',ty'⟩ := hl r (c.z (-2000)) rp.le (c.z_pos _).le A g
    (u.clip (-r) r) (x₀.clip (-r) r) (y.clip (-r) r)
    (u.inRange_clip (neg_le_self rp.le))
    (x₀.inRange_clip (neg_le_self rp.le))
    (y.inRange_clip (neg_le_self rp.le))
    ((mist_clip ..).trans hx₀) (by
      intro i U hr a ha _ q
      have rr : rename (g U) (x₀.clip (-r) r) = (rename (g U) x₀).clip (-r) r := by
        simp [rename,Score2.clip]
      rw [rr, flag_clip, flag_clip]
      exact (mist_clip ..).trans (rot i U hr a ha))
  refine ⟨y',by simpa only [one_mul] using hy',?_,?_⟩
  · have e : (F.fee _).pay y' ≤ (F.fee _).toll r y' :=
      le_add_of_nonneg_right (EReal.coe_nonneg.mpr (mul_nonneg rp.le (Fee.total_nonneg _)))
    rw [c.cost_eq] at ty'
    apply ((e.trans ty').trans (add_le_add_left (hu.toll (v.slopeR s hr) rp.le) _)).trans
    rw [← EReal.coe_add]
    apply EReal.coe_le_coe
    have hp : c.P^c.m ≤ c.q := by
      refine (pow_le_pow_left₀ (zero_le_one.trans v.big.P_one) ?_ _).trans v.big.P_budget
      tropical [v.big.P_one,v.big.stock]
    tropical unfold [Tempo.z] [hp, v.big.stock, v.cash s hr, hr.pos]
  · have hd' : dist (y.clip (-r) r) y' ≤ R⁻¹ := by
      have hs := (dist_sq_mist rp.le (y.inRange_clip (neg_le_self rp.le)) hy').trans
        (mul_le_mul_of_nonneg_left dy' (by positivity))
      have hp : 0 ≤ dist (y.clip (-r) r) y' := dist_nonneg
      tropical unfold [Tempo.M, Tempo.z] [hs,hp,v.big.stock,v.big.gap,hr.upper,hr.pos]
    apply (dist_triangle4 _ y (y.clip (-r) r) _).trans
    obtain ⟨y₀,g₀,⟨d,hd,dd⟩,eq⟩ := hy
    have he := dist_triangle4 y₀ d (d.clip (-r) r) (y₀.clip (-r) r)
    rw [dist_comm d (d.clip _ _),dist_comm (d.clip _ _) (y₀.clip _ _)] at he
    apply (add_le_add (add_le_add hz le_rfl) hd').trans
    rw [eq, ← Pixel.rotate_clip _ v.slot, Pixel.dist_rotate _ v.slot]
    tropical unfold [Tempo.depth, Tempo.z] [he,dd,hd.tail.tail _ rp,
      Score2.dist_clip_clip_le y₀ d (-r) r,hr.pos,hr.upper,v.big.stock]

end Ticket
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
