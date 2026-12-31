module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Clip.Defect

/-!
# Accounting for clipped operators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


variable {L : Type} [Lattice L] [Ranked L] {o : L} {F G H : Clip L}

/-- Pre-image dominance at one reference. -/
def Below (o : L) (F G : Clip L) := ∀ y, F.pre o y ≤ G.pre o y

/-- Equality of effect on inverse images. -/
def Same (o : L) (F G : Clip L) := ∀ y, F.pre o y = G.pre o y

theorem Same.refl : Same o F F := fun _ => rfl
theorem Same.symm (h : Same o F G) : Same o G F := fun y => (h y).symm
theorem Same.trans (h : Same o F G) (k : Same o G H) : Same o F H :=
  fun y => (h y).trans (k y)
theorem Same.below (h : Same o F G) : Below o F G := fun y => (h y).le

theorem Same.mul_right (h : Same o F G) (H : Clip L) : Same o (F*H) (G*H) :=
  fun _ => by rw [Clip.mul_pre,Clip.mul_pre,h]

variable [Window L]

theorem Below.fee (h : Below o F G) (c) : F.fee o c ≤ G.fee o c :=
  sub_le_sub_right (rk_mono (h _)) _

theorem Below.pay (h : Below o F G) (c) : G.pay o c ≤ F.pay o c := by
  rw [G.pay_eq,F.pay_eq]
  exact sub_le_sub_left (h.fee c) _


theorem Same.fee (h : Same o F G) (c) : F.fee o c = G.fee o c :=
  le_antisymm (h.below.fee c) (h.symm.below.fee c)

theorem Same.pay (h : Same o F G) (c) : F.pay o c = G.pay o c := by
  rw [F.pay_eq,G.pay_eq,h.fee]

/-- Charge (or mean cost) of an operator. Once tightened, independent of reference. -/
structure Costs (F : Clip L) (a : ℝ) : Prop where
  tight : F.Tight
  rank (x) : rk (F.action x) = rk x - a

variable {a b : ℝ}

namespace Costs

theorem of_at (t : F.Tight) (h : rk (F.action o) = rk o - a) :
    Costs F a where
  tight := t
  rank x := by
    have u := t.models.gap_map x o
    have v := t.models.gap_map o x
    unfold gap at u v
    rw [inf_comm,inf_comm o x] at v
    linarith

theorem one : Costs (1 : Clip L) 0 := ⟨.one, by intro; simp⟩

theorem mul (h : Costs F a) (k : Costs G b) : Costs (F*G) (a+b) where
  tight := h.tight.mul k.tight
  rank _ := by rw [h.tight.action_mul k.tight, RelIso.mul_apply,h.rank,k.rank]; ring

theorem fee_of (h : Costs F a) (k : F.TightAt o b) : F.fee o b = a := by
  rw [h.tight.models.toStationary.fee_img, h.tight.models.img_eq,
    sup_eq_left.mpr (h.tight.tightAt_iff.mp k), h.rank]
  ring

theorem tail (h : Costs F a) (o : L) : ∃ b, ∀ c, b ≤ c → F.fee o c = a := by

  obtain ⟨b,hb⟩ := reach o (F.action o)
  have k := h.tight.tightAt_iff.mpr (le_roll_iff.mp hb)
  exact ⟨b, fun c hc => (k c hc).trans (h.fee_of k)⟩

theorem le (h : Costs F a) (x c) : F.fee x c ≤ a := by
  obtain ⟨b,k⟩ := h.tail x
  exact (F.fee_mono x (le_max_left c b)).trans_eq (k _ (le_max_right ..))

theorem mono (h : Costs F a) (k : Costs G b) (e : Below o F G) : a ≤ b := by
  obtain ⟨c,hc⟩ := h.tail o
  rw [← hc c le_rfl]
  exact (e.fee c).trans (k.le ..)

theorem of_tail (hs : F.Stationary) (k : ∀ c, b ≤ c → F.fee o c = a) :
    Costs F a := by
  have kb : F.TightAt o b := fun c hc => (k c hc).trans (k b le_rfl).symm
  have t := hs.tight kb
  apply of_at (o := o) t
  rw [← k b le_rfl,hs.fee_img,t.models.img_eq,sup_eq_left.mpr (t.tightAt_iff.mp kb)]
  ring

theorem of_same (h : Costs F a) (hs : G.Stationary) (e : Same o G F) : Costs G a := by
  obtain ⟨b,k⟩ := h.tail o
  exact of_tail (b := b) hs (fun c hc => (e.fee c).trans (k c hc))

end Costs

theorem Below.tight (h : Below o F G) (hs : F.Stationary) (t : G.Tight) : F.Tight := by
  obtain ⟨b,hb⟩ := reach o (G.action o)
  exact hs.tight ((t.tightAt_iff.mpr (le_roll_iff.mp hb)).of_pre_le h)


theorem pay_subadd {F G : Clip L} (g : G.Stationary) (o : L) (a b) :
    (F*G).pay o (a+b) ≤ F.pay o a + G.pay o b := by
  rw [Clip.pay,Clip.mul_img]
  rcases le_total a 0 with h|h
  · have k (x) : F.img (G.img x o) o ≤ G.img x o :=
      (F.img_le ..).trans (sup_le le_rfl (G.le_img ..))
    exact (gap_mono_left (k _) o).trans
      ((G.pay_mono o (by linarith : a+b ≤ b)).trans (le_add_of_nonneg_left (F.pay_nonneg ..)))
  rw [add_comm (F.pay ..)]
  apply (gap_triangle _ (F.img (roll a o) o) _).trans
  apply add_le_add _ le_rfl
  apply (F.gap_img_left ..).trans
  apply (gap_mono_left (G.img_mono le_rfl (le_roll h _)) _).trans
  rw [← roll_roll,g.img_roll,gap_roll]
  exact le_rfl

theorem tightAt_mul (f : F.Tight) (g : G.Tight)
    (h : F.TightAt o a) (k : G.TightAt o b) : (F*G).TightAt o (a+b) := by
  rw [(f.mul g).tightAt_iff,f.action_mul g,RelIso.mul_apply]
  calc
    _ = roll (-b) (roll (-a) o) := by rw [roll_roll,neg_add_rev]
    _ ≤ roll (-b) (F.action o) := (roll _).monotone (f.tightAt_iff.mp h)
    _ ≤ _ := by rw [← f.models.roll_map]; exact F.action.monotone (g.tightAt_iff.mp k)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
