module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Title
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
import OAI.NumberTheory.Langlands.GaloisReciprocity.SeatTranslate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Volley.WideShot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-!
# Title comparisons under crossing boxes
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

variable {R : Arith} {g : Geo} {k : Seat R g.K} {p : Nat.Primes} {w : ℝ}

lemma nests_cross {x y : Pitch.Box} {i} {a b}
    (law : k.Laws) (hp : p ∈ k.m.retained)
    (hi : i ≠ 0) (h : Cross p i y x a b) (C) :
    k.Nests C p (-b) (-a) x.profile y.profile := by
  have f : Cross p i y x 0 (b-a) :=
    ⟨h.band,h.age,sub_nonneg.mpr h.le,by simpa using h.bound⟩
  have n := Volley.nest_cross_box law hp hi f C
  unfold Seat.Nests at *
  filter_upwards [n] with u hn
  have e : Arith.width (-(b-a)) 0 = Arith.width (-b) (-a) := by
    rw [Arith.width,Arith.width,neg_sub_neg,zero_sub,neg_neg]
  have z := (k.moveWindow C u p e).monotone hn
  unfold Seat.aper at z
  rw [(law.station hp).move_sp,(law.station hp).move_sp] at z
  exact z

variable {M : MountOp g.S R} {x y : Pitch.Box} {A : Alphabet}
    (law : k.Laws) (titles : HasTitles g k M) (hp : g.K.good p)
    (hx : x.mass < w) (hy : y.mass < w)
include law titles hp hx hy

public theorem title_le (h : x ≤ y) (a b) (z : Ray g → g.S.Cut A) :
    title g k M w p a b x.band x.profile z ≤ title g k M w p a b y.band y.profile z := by
  have wx := Watches.box g.K p x
  have sx : (x.profile (G := g.K.G)).mass < w := by simpa only [Box.mass_profile] using hx
  rw [(titles hp wx sx).up h.1]
  have n : k.Nests (M.r.tile A) p a b x.profile y.profile :=
    law.nests_mono _ (law.retained hp) (Eventually.of_forall (Box.profile_mono h))
  rw [← (titles hp (Watches.box g.K p y) (w := w) (by simpa only [Box.mass_profile] using hy)).nest
    (wx.up h.1) sx n]
  exact inf_le_left

public theorem title_cross {a b i} (h : Cross p i y x a b) (z : Ray g → g.S.Cut A) :
    title g k M w p (-b) (-a) x.band x.profile (z ∘ rebase i) ≤
    title g k M w p (-b) (-a) y.band y.profile z := by
  by_cases hi : i = 0
  · subst i
    have : z ∘ rebase 0 = z := by funext τ; exact congrArg z (by funext j; simp [rebase])
    rw [this]
    exact title_le law titles hp hx hy ⟨le_of_eq (by simpa using h.band),h.age.le⟩ ..
  have e : x.band = pitched p y.band i := h.band
  have wx := Watches.box_pitch g.K e
  have sx : (x.profile (G := g.K.G)).mass < w := by simpa only [Box.mass_profile] using hx
  rw [e,(titles hp wx sx).pitch]
  rw [← (titles hp (Watches.box g.K p y) (w := w) (by simpa only [Box.mass_profile] using hy)).nest
    wx sx (nests_cross law (law.retained hp) hi h _)]
  exact inf_le_left

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
