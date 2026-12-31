module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.UL.WindowUL

/-!
# Interpolating between windows

Ultralimit of the blend map between possibly distant windows. This is how
we'll move prices in the convexity argument. The same clipped operator
can act globally in the three windows. Even without a uniform tightness
bound along representatives, we can compare these actions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter Topology

namespace UL
variable {I : Type} {u : Ultrafilter I} {L : I → Type}
  [∀ i, Lattice (L i)] [∀ i, Ranked (L i)] [∀ i, Window (L i)]
  {l m r X Y Z : ∀ i, L i} {t : Fraction}

/-- Asymptotically geodesic references. -/
def Chord (u : Ultrafilter I) (t : Fraction) (l m r : ∀ i, L i) : Prop :=
  Obs (base u m) (fun i => blend t (l i) (r i))

theorem Chord.of_eq (h : ∀ i, blend t (l i) (r i) = m i) : Chord u t l m r := by
  unfold Chord
  simp_rw [h]
  exact obs_base ..

namespace Chord

variable (c : Chord u t l m r) {x : Space u l} {z : Space u r}

/-- Blend two representatives. -/
def cross (_c : Chord u t l m r) (x : Space u l) (z : Space u r) : Space u m :=
  point u m fun i => blend t (x.rep i) (z.rep i)

include c

theorem finite (hx : FiniteShift u l X) (hz : FiniteShift u r Z) :
    FiniteShift u m (fun i => blend t (X i) (Z i)) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hx
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := hz

  unfold Chord at c
  refine (c.finite.rolls ((1-t.val)*a+t.val*p)).mono (c.finite.rolls ((1-t.val)*b+t.val*q)) ?_ ?_
  · simpa only [blend_roll] using ha.blends hp t
  · simpa only [blend_roll] using hb.blends hq t

theorem across (hx : Obs x X) (hz : Obs z Z) :
    Obs (c.cross x z) (fun i => blend t (X i) (Z i)) :=
  (obs_point (c.finite (rep x).finite (rep z).finite)).change
    (((rep x).under hx).blends ((rep z).under hz) t)
    ((hx.under (rep x)).blends (hz.under (rep z)) t)

@[simp] theorem base_cross : c.cross (base u l) (base u r) = base u m :=
  (c.across (obs_base ..) (obs_base ..)).uniq c

theorem mono {x' : Space u l} {z' : Space u r} (hx : x ≤ x') (hz : z ≤ z') :
    c.cross x z ≤ c.cross x' z' :=
  ((c.across (rep x) (rep z)).le_iff (c.across (rep x') (rep z'))).mpr
    ((((rep x).le_iff (rep x')).mp hx).blends (((rep z).le_iff (rep z')).mp hz) t)

theorem rolls (x : Space u l) (z : Space u r) (a b) :
    c.cross (roll a x) (roll b z) = roll ((1-t.val)*a+t.val*b) (c.cross x z) :=
  (c.across ((rep x).rolls _) ((rep z).rolls _)).eq
    ((c.across (rep x) (rep z)).rolls _) fun _ => blend_roll ..

theorem rank (x : Space u l) (z : Space u r) :
    rk (c.cross x z) = (1-t.val) * rk x + t.val * rk z := by
  have h := ((rep x).rank.const_mul (1-t.val)).add ((rep z).rank.const_mul t.val)
  have h' := h.add (Obs.rank c)
  rw [rk_base, add_zero] at h'
  refine tendsto_nhds_unique (c.across (rep x) (rep z)).rank (h'.congr fun i => ?_)
  simp only [rk_blend]
  ring

variable {F : ∀ i, Clip (L i)}

theorem img (hf : ∀ i, (F i).Stationary)
    (x x' : Space u l) (z z' : Space u r) :
    (clip u m F).img (c.cross x z) (c.cross x' z') ≤
      c.cross ((clip u l F).img x x') ((clip u r F).img z z') :=
  ((c.across (rep x) (rep z)).img (c.across (rep x') (rep z')) F).mono
    (c.across ((rep x).img (rep x') F) ((rep z).img (rep z') F))
    fun i => (hf i).img_blend ..

/-- Payoff convexity from gap. -/
theorem pay (hf : ∀ i, (F i).Stationary)
    (x : Space u l) (z : Space u r) (a b) :
    (clip u m F).pay (c.cross x z) ((1-t.val)*a+t.val*b) ≤
      (1-t.val) * (clip u l F).pay x a + t.val * (clip u r F).pay z b := by
  simp_rw [Clip.pay, gap_eq, sup_eq_left.mpr (Clip.le_img ..)]
  rw [← rolls]
  have h := rk_mono (c.img hf (roll a x) x (roll b z) z)
  rw [rank] at h ⊢
  linarith only [h]


/-- The image action is subaffine. -/
theorem action (hf : ∀ i, (F i).Stationary) (hl : (clip u l F).Tight)
    (hm : (clip u m F).Tight) (hr : (clip u r F).Tight)
    (x : Space u l) (z : Space u r) :
    (clip u m F).action (c.cross x z) ≤
      c.cross ((clip u l F).action x) ((clip u r F).action z) := by
  have h := c.img hf x ((clip u l F).action x) z ((clip u r F).action z)
  rw [hm.models.img_eq, hl.models.img_eq, hr.models.img_eq, sup_idem, sup_idem] at h
  exact le_sup_left.trans h

end Chord

end UL
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

