module
public import OAI.NumberTheory.RankCircuits.Lens.Stencil

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096

namespace Slot.RadSub
variable {s S : Slot} (h : s.RadSub S)
include h

theorem cell : S.Cell s.a s.b := ⟨h.1,s.lt.le,h.2.1⟩
theorem t : s.t = S.t := h.2.2

theorem le : s ≤ S := (le_def ..).mpr ⟨HB.subset.mpr ⟨h.1,h.2.1⟩,h.t.le⟩

theorem muOn : S.muOn s.a s.b = s.mu := by
  rw [h.cell.muOn,← h.t,← muOn_full,s.full.muOn]

theorem nuOn : S.nuOn s.a s.b = s.nu := by rw [h.cell.nuOn,← h.t,nu]

theorem mod {g : Scale} (hg : S.Mod g) : s.Mod g := by trop [s.lt,S.b_le]

omit h

theorem refl (s : Slot) : s.RadSub s := ⟨le_rfl,le_rfl,rfl⟩

theorem trim (s : Slot) (l r : ℝˢ) : (s.trim l r).RadSub s :=
  have h := HB.subset.mp ((le_def ..).mp (trim_le s l r)).1
  ⟨h.1,h.2,s.trim_t l r⟩

end Slot.RadSub

theorem Slot.rel_width (s : Slot) :
    s.a * s.ell ≤ s.b - s.a ∧ s.b - s.a ≤ s.b * s.ell := by
  have h := s.full.width
  rw [s.muOn_full,mu] at h
  have ht := s.t_pos
  constructor <;> apply le_of_mul_le_mul_left _ ht <;> cash

theorem Slot.ell_ratio (s : Slot) : s.ell = hlog (s.b / s.a) := by standardize; rfl


@[internal,trop_unfold] def HitAlign (s t : Slot) (P : ℝˢ) :=
  0 < P ∧ t.a = P*s.a ∧ t.b = P*s.b

namespace HitAlign
variable {s t : Slot} {P : ℝˢ} (h : HitAlign s t P)
include h

theorem pos : 0 < P := h.1
theorem left : t.a = P*s.a := h.2.1
theorem right : t.b = P*s.b := h.2.2

theorem ratio : s.b/s.a = t.b/t.a := by cash [h.left,h.right,h.pos,s.a_pos]

theorem ell : s.ell = t.ell := by rw [s.ell_ratio,t.ell_ratio,h.ratio]

theorem dim_low (p : HPrime) :
    hitDim s t p = s.nu * t.t * (p.log / P) := by
  rw [hitDim, Slot.nu, Slot.nu, h.left, h.right]
  rw [mul_inv, mul_inv]; ring

theorem dim_wt (p : HPrime) :
    hitDim s t p = hitVolume s t / t.ell * (p.log / P) := by
  rw [h.dim_low,hitVolume,Slot.mu]
  cash [t.ell_pos]

end HitAlign


namespace HitSide
variable (n : HitSide) (L H : Slot) (p : HPrime)

@[simp] theorem lo_low : lo.low L H p = L := rfl
@[simp] theorem hi_high : hi.high L H p = H := rfl
@[simp] theorem lo_tile : lo.tile L H p = lo.high L H p := rfl
@[simp] theorem hi_tile : hi.tile L H p = hi.low L H p := rfl

@[simp] theorem lo_nar : lo.nar L H = L := rfl
@[simp] theorem hi_nar : hi.nar L H = H := rfl
@[simp] theorem lo_wide : lo.wide L H = H := rfl
@[simp] theorem hi_wide : hi.wide L H = L := rfl

theorem low_sub : (n.low L H p).RadSub L := by
  cases n
  · exact .refl L
  · exact Slot.RadSub.trim ..

theorem high_sub : (n.high L H p).RadSub H := by
  cases n
  · exact Slot.RadSub.trim ..
  · exact .refl H

theorem tile_sub : (n.tile L H p).RadSub (n.wide L H) := by
  cases n
  · exact lo.high_sub ..
  · exact hi.low_sub ..

theorem inside_full (S : HFinset hPrimes) :
    n.inside L H S (n.wide L H).a (n.wide L H).b = S := by
  apply HFinset.ext
  intro p
  have h := n.tile_sub L H p
  rw [mem_inside]
  exact and_iff_left ⟨h.1,h.2.1⟩


/-- Send a narrow frequency into wide coordinates. -/
@[internal] def send (x : ℝˢ) : ℝˢ := n.pick (p.num * x) (x / p.num)

theorem eligible_iff :
    n.Eligible L H p ↔ (n.wide L H).a ≤ n.send p (n.nar L H).a ∧
      n.send p (n.nar L H).b ≤ (n.wide L H).b := by
  cases n
  · change (_ / _ ≤ _ ∧ _ ≤ _ / _) ↔ H.a ≤ _ * _ ∧ _ * _ ≤ H.b
    rw [div_le_iff₀ L.a_pos, le_div_iff₀ L.b_pos]
    rfl
  · change (_ / _ ≤ _ ∧ _ ≤ _ / _) ↔ L.a ≤ _ / _ ∧ _ / _ ≤ L.b
    rw [div_le_iff₀ L.b_pos, le_div_iff₀ L.a_pos, le_div_iff₀ p.num_pos,
      div_le_iff₀ p.num_pos, mul_comm _ L.a, mul_comm _ L.b, and_comm]
    rfl

namespace Eligible
variable {n L H p} (e : n.Eligible L H p)
include e

theorem tile :
    (n.tile L H p).a = n.send p (n.nar L H).a ∧
    (n.tile L H p).b = n.send p (n.nar L H).b := by
  obtain ⟨a,b⟩ := (n.eligible_iff ..).mp e
  have c : n.send p (n.nar L H).a < n.send p (n.nar L H).b := by
    cases n
    · exact mul_lt_mul_of_pos_left L.lt p.num_pos
    · exact div_lt_div_of_pos_right H.lt p.num_pos
  have := Slot.Cell.trim ⟨a,c.le,b⟩ c
  cases n <;> exact this


theorem align : HitAlign (n.low L H p) (n.high L H p) p.num := by
  refine ⟨p.num_pos, ?_⟩
  cases n
  · exact e.tile
  · have h := e.tile
    rw [hi_tile, hi_nar] at h
    rw [hi_high, h.1, h.2]
    simp only [send, pick_hi]
    constructor <;> cash [p.num_pos]

theorem low_ell : (n.low L H p).ell = (n.nar L H).ell := by
  cases n with
  | lo => rfl
  | hi => exact e.align.ell

theorem high_ell : (n.high L H p).ell = (n.nar L H).ell :=
  e.align.ell.symm.trans e.low_ell

theorem tile_ell : (n.tile L H p).ell = (n.nar L H).ell := by
  cases n with
  | lo => exact e.high_ell
  | hi => exact e.low_ell

theorem num : hitRatio L H / 2 ≤ p.num ∧ p.num ≤ 2 * hitRatio L H := by
  cases n <;>
    simp only [Eligible,left,right,pick_lo,pick_hi,hitRatio] at e ⊢ <;>
    constructor <;> cash [L.lt,H.lt,L.a_pos,H.a_pos,L.b_le,H.b_le]

end Eligible

theorem card_le (S : HFinset hPrimes) (h : ∀ ⦃p : HPrime⦄, p ∈ S → n.Eligible L H p) :
    (HFinset.card S : ℝˢ) ≤ 2 * hitRatio L H :=
  HPrime.card_le (by trop) fun _ hp => (h hp).num.2


theorem dim_pos : 0 < n.dim L H p := by unfold dim; trop

theorem error_pos : 0 < n.error L H := by trop

namespace Stencil
variable {n L H} {S : HFinset hPrimes}

theorem of_eligible (pnt : PNT.Effective) (small : n.error L H ≺ 1) :
    n.Stencil L H (n.eligible L H) where
  pnt := pnt
  small := small
  hit := fun _ h => mem_eligible.mp h
  few := by
    have : (HFinset.card (n.eligible L H \ n.eligible L H) : ℝˢ) = 0 := by
      generalize n.eligible L H = A; standardize; simp
    trop

theorem of_omit (pnt : PNT.Effective) (small : n.error L H ≺ 1)
    (A : HFinset hPrimes)
    (hA : (HFinset.card A : ℝˢ) ≼ hsqrt (hitRatio L H)) :
    n.Stencil L H (n.eligible L H \ A) where
  pnt := pnt
  small := small
  hit := fun _ h => mem_eligible.mp (HFinset.mem_sdiff.mp h).1
  few := by
    have : ((HFinset.card (n.eligible L H \ (n.eligible L H \ A))) : ℝˢ) ≤ HFinset.card A := by
      generalize n.eligible L H = B
      standardize; gcongr
      intro p hp
      simp only [Finset.mem_sdiff] at hp; tauto
    trop


variable (st : n.Stencil L H S)
include st

theorem card_le : (HFinset.card S : ℝˢ) ≤ 2 * hitRatio L H :=
  n.card_le L H S st.hit

theorem light {g : Scale} (h : g.Mod (hitRatio L H)) : g.Light S :=
  ⟨by trop [st.card_le]⟩

theorem inf : 1 ≺ hitRatio L H := by trop [st.small]

theorem wide_mod {g : Scale} (rd : n.Reads L H g) : g.Mod (n.wide L H).ell⁻¹ := by
  trop [st.small]

theorem good {g : Scale} (rd : n.Reads L H g) (hl : L.Mod g) (hh : H.Mod g) :
    L.Good g ∧ H.Good g := by
  have hw := st.wide_mod rd
  unfold Reads at rd
  cases n <;> simp only [lo_wide,hi_wide,lo_nar,hi_nar] at hw rd <;> trop

end Stencil

end HitSide
end OAI.NumberTheory.RankCircuits.Square
