module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Stencil
import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic

/-!
# Flow of current coupons

A frame picks a mask at each outer date. The current price
uses the actual aperture (the rational at that date).
In particular: additions concatenate exactly; weakening the
yaw with valid relief decreases current rates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology

open Pillar (addC)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {R : Turret}

namespace Frame
variable (f : Frame Ω R) (k : R.Pick)
variable {i j : R.Aperture} {a b : e.O.Fee}

abbrev current (j : R.Aperture) (a : e.O.Fee) (t : R.T) : s.Pair → ℝ :=
  e.coupon (f.n t) (f.spot k t) (Drift.seq j t) a

lemma add (i j : R.Aperture) (a b : e.O.Fee) (t) :
    f.current k (i+j) (a+b) t = f.current k i a t + f.current k j b t := by
  unfold current
  rw [Drift.seq_add,Pi.add_apply,Rat.cast_add,Eagle.coupon_add]

lemma cover {n : ℕ} {A : Fin n → e.O.Fee} (c : FaceCover A b) (j t) :
    FaceCover (fun i => f.current k j (A i) t) (f.current k j b t) := by
  intro x
  obtain ⟨i,l⟩ := c (e.site (f.n t) x)
  refine ⟨i,?_⟩
  simp only [current,Eagle.coupon]
  split
  · gcongr
  · exact le_rfl


lemma monotone (l : a ≤ b) (j t) : f.current k j a t ≤ f.current k j b t :=
  Eagle.coupon_mono l _ _ _

lemma shift {x : ℝ} (hx : 0 ≤ x) (j a t) :
    f.current (e := e) k j (addC a x) t ≤ addC (f.current k j a t) x := by
  intro z
  change _ ≤ f.current k j a t z + x
  unfold current Eagle.coupon
  split
  · exact (add_assoc ..).symm.le
  · simpa only [zero_add]

lemma erase {j a t} (h : 0 ≤ f.current (e := e) k j a t)
    {x : ℝ} (hx : 0 ≤ x) :
    Epic.Crate.eraseFee (f.current k j (addC a x) t) x = f.current k j a t := by
  funext z
  change max 0 (f.current k j (addC a x) t z - x) = _
  have h : 0 ≤ f.current k j a t z := h z
  unfold current Eagle.coupon at *
  split
  · next v =>
      rw [ite_eq_left v] at h
      simp only [addC, ← add_assoc, add_sub_cancel_right, max_eq_right h]
  · exact max_eq_left (sub_nonpos.mpr hx)

variable {f}
namespace Good

lemma tends (g : f.Good) (i : R.Aperture) :
    Tendsto (fun t => (f.n t, (Drift.seq i t : ℝ))) R.U.f
      (atTop ×ˢ 𝓝 (Drift.limitHom _ i)) :=
  g.late.prodMk (Drift.tendsto i)

variable (g : f.Good) (v : e.Valid)
include g v

lemma small (hj : 0 < Drift.limitHom _ j) (ha : e.O.Valid a) :
    ∀ᶠ t in R.U.f, SmallFee (f.current k j a t) := by
  filter_upwards [(g.tends j).eventually (v.coupon_nonneg hj ha.mem),
    (Drift.tendsto j).eventually (lt_mem_nhds hj)] with t nn hj
  obtain ⟨c,d,h⟩ := v.coupon_bounded hj.le ha.mem (f.n t)
  exact ⟨nn _, c,d,h _⟩

lemma le (l : ∀ᶠ t in R.U.f, Drift.seq i t ≤ Drift.seq j t) (h : a ≤ b) :
    ∀ᶠ t in R.U.f, f.current k i a t ≤ f.current k j b t := by
  have u := (g.late.prodMk tendsto_const_nhds).eventually
    (v.coupon_nonneg one_pos e.O.costs.zero_mem)
  filter_upwards [u,l] with t nn le z
  have n : 0 ≤ e.coupon (f.n t) (f.spot k t) 1 0 z := nn _ z
  unfold current
  unfold Eagle.coupon at *
  split
  · next p =>
      rw [ite_eq_left p,Pi.zero_apply,one_mul,add_zero] at n
      exact add_le_add (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr le) n) (h _)
  · exact le_rfl

lemma via (hj : 0 < Drift.limitHom _ j) (ha : e.O.Valid a) {b} (hb : e.P.O.Valid b) (d) :
    ∀ᶠ t in R.U.f,
      f.current k j (a + e.via d b) t ⊔ e.toll d b =
      f.current k j a t + e.toll d b :=
  ((g.tends j).eventually (v.coupon_via hj ha.mem hb d)).mono fun _ h => h _

end Good
end Frame
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
