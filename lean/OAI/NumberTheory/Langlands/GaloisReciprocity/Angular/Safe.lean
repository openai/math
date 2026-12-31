module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Tail
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.GaloisReciprocity.Defect

/-!
# Safe scores and cheap approximations

Accounting independent of synthesis parameters. `Safe f C D x`: size D,
fee controlled at all clipping radii, weak fourth tail. This is used
for intermediate steps throughout the synthesis circuits, before the
leaf rotations.

`Proxy f x R cost error`: approximation by bounded score, with **signed**
payment cost (thus can always enlarge the radius).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

variable {S : Static} {X : Screen S}

/-- Accounting with fee unit C, size D. -/
structure Safe (f : Fee X) (C D : ℝ) {A} (x : X.Flag A) : Prop where
  nonneg : 0 ≤ C
  one : 1 ≤ D
  tail : Tail x D
  clipped : Clipped f x (D^2*C)

/-- Cheap approximation, with signed payment. -/
def Proxy (f : Fee X) {A} (x : X.Flag A) (R cost error : ℝ) : Prop :=
  ∃ y : X.Flag A, y.InRange (-R) R ∧ f.pay y ≤ ↑cost ∧ dist x y ≤ error

variable {f : Fee X} {A : Alphabet} {x y : X.Flag A} {C D R : ℝ}

lemma Slope.mono {C' : ℝ} (h : Slope f C) (hc : C ≤ C') : Slope f C' where
  rank := h.rank
  nonneg := h.nonneg.trans hc
  bound z := by
    refine le_trans (EReal.coe_le_coe ?_) (h.bound z)
    have hr : rk z ≤ 1 := by simpa [h.rank] using rk_mono (le_top (a := z))
    have : 0 ≤ 1 - rk z := by linarith
    gcongr

namespace Safe

lemma relax {C' D' : ℝ} (h : Safe f C D x) (hc : C ≤ C') (hd : D ≤ D') :
    Safe f C' D' x where
  nonneg := h.nonneg.trans hc
  one := h.one.trans hd
  tail := h.tail.mono hd
  clipped := h.clipped.mono (by tropical [h.one, h.nonneg, hc, hd])

lemma mono {D' : ℝ} (h : Safe f C D x) (hd : D ≤ D') : Safe f C D' x := h.relax le_rfl hd

lemma add {E : ℝ} (hs : Slope f C) (hx : Safe f C D x) (hy : Safe f C E y) :
    Safe f C (100 * (D+E)) (x+y) where
  nonneg := hx.nonneg
  one := by tropical [hx.one, hy.one]
  tail := (hx.tail.add hy.tail).mono (by tropical [hx.one, hy.one])
  clipped := (hx.clipped.add hy.clipped hs (D := D + E) (by tropical [hx.one, hy.one])
    (add_le_add hx.tail.size hy.tail.size)).mono (by tropical [hx.one, hy.one, hx.nonneg])

lemma run_iff {B} (p : Port A B) :
    Safe f C D (X.run p x) ↔ Safe f C D x := by
  constructor
  · rintro ⟨hc, hd, ht, hf⟩
    exact ⟨hc, hd, (Tail.run_iff p).mp ht, (clipped_run p).mp hf⟩
  · rintro ⟨hc, hd, ht, hf⟩
    exact ⟨hc, hd, (Tail.run_iff p).mpr ht, (clipped_run p).mpr hf⟩

lemma run (h : Safe f C D x) {B} (p : Port A B) : Safe f C D (X.run p x) :=
  (run_iff _).mpr h

lemma play (hc : f.total ≤ C) (hd : 1 ≤ D) {x : S.Flag A} (hx : Tail x D) :
    Safe f C D (X.play x) where
  nonneg := f.total_nonneg.trans hc
  one := hd
  tail := hx.play X
  clipped := (clipped_play f x).mono (by tropical [hx.size, hc, f.total_nonneg, hd])

lemma adjoin {B} {E : ℝ} {d : S.Flag B} (hs : Slope f C)
    (hx : Safe f C D x) (hd : Tail d E) (he : 1 ≤ E) :
    Safe f C (100 * (D+E)) (X.adjoin x d) :=
  add hs (hx.run _) ((play hs.total_le he hd).run _)

lemma toll (hs : Slope f C) (hx : Safe f C D x) (hr : 0 ≤ R) :
    f.toll R (x.clip (-R) R) ≤ ↑((D^2 + R)*C : ℝ) := by
  rw [Fee.toll, add_mul, EReal.coe_add]
  exact add_le_add (hx.clipped _ hr) (EReal.coe_le_coe
    (mul_le_mul_of_nonneg_left hs.total_le hr))

lemma proxy (hx : Safe f C D x) (hr : 0 < R) : Proxy f x R (D^2*C) (D^2/R) :=
  ⟨_, x.inRange_clip (by linarith), hx.clipped R hr.le,
    (dist_comm ..).trans_le (hx.tail.tail R hr)⟩

end Safe
namespace Proxy

variable {P e : ℝ}

lemma mono {R' P' e' : ℝ} (h : Proxy f x R P e)
    (hr : R ≤ R') (hp : P ≤ P') (he : e ≤ e') : Proxy f x R' P' e' :=
  h.imp fun _ ⟨a, b, c⟩ ↦
    ⟨a.mono (neg_le_neg hr) hr, b.trans (EReal.coe_le_coe hp), c.trans he⟩

lemma transfer {e' : ℝ} (h : Proxy f x R P e) (hy : dist y x ≤ e') :
    Proxy f y R P (e+e') :=
  h.imp fun _ ⟨a, b, c⟩ ↦
    ⟨a, b, (dist_triangle _ x _).trans ((add_le_add hy c).trans_eq (add_comm ..))⟩

lemma run (h : Proxy f x R P e) {B} (p : Port A B) : Proxy f (X.run p x) R P e := by
  obtain ⟨y, hy, hp, he⟩ := h
  exact ⟨_, X.run_inRange p hy, by simpa, by simpa⟩

lemma add {r p d : ℝ} (hx : Proxy f x R P e) (hy : Proxy f y r p d) :
    Proxy f (x+y) (R+r) (P+p) (e+d) := by
  obtain ⟨x', ha, hb, hc⟩ := hx
  obtain ⟨y', hd, hu, hv⟩ := hy
  refine ⟨x'+y', ?_, ?_, (dist_sum_le ..).trans (add_le_add hc hv)⟩
  · rw [neg_add]
    exact ha.add hd
  · rw [EReal.coe_add]
    exact (f.pay_add_le ha.bounded hd.bounded).trans (add_le_add hb hu)

lemma play (f : Fee X) {x : S.Flag A} (hx : Tail x D) (hr : 0 < R) :
    Proxy f (X.play x) R (D*f.total) (D^2/R) :=
  ⟨_, (X.play x).inRange_clip (by linarith),
    ((clipped_play f x).mono (mul_le_mul_of_nonneg_right hx.size f.total_nonneg)) R hr.le,
    (dist_comm ..).trans_le ((hx.play X).tail R hr)⟩

end Proxy
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
