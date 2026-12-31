module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure.Asymptotic
import OAI.NumberTheory.Langlands.Degree.PaySlice
import OAI.NumberTheory.Langlands.Degree.Squeeze
import OAI.NumberTheory.Langlands.RectangularProfile
import OAI.Combinatorics.Langlands.GapSup

/-!
# Transport through a seam

Assume a valid peeler. We prove a product through the
seam that roughly lands in a kernel also lands in the
target's upper part if the two inputs have high slopes
(`Span.transport`). By a squeeze estimate in the triangle,
with tail control uniform in the thickness of the seam by
accounting through the catalytic side.

Deduce that rises from drives are stable under peel.
For stable families we can bound the exit rank through any
slot by the stable rank times the slot mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure

open ArithmeticIntersections Arith _root_.MeasureTheory Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} [Compatible R]
variable {S : Seat R K} {P : S.Peeler} {C : R.Bundle}
variable {A L : Profile K.G} {B : S.Ink C}

variable {d e : ℝ} {M : S.Seam d e}
variable {x x' : (S.ET C d).Cut} {y y' : (S.ET C e).Cut} {F : Profile K.G}

/-- Fix two widths. -/
structure Span (P : S.Peeler) (d e : ℝ) : Prop extends Stage P where
  pos : 0 < e
  le : e ≤ d

/-- One triangle calculation. -/
structure Frame (M : S.Seam d e) : Prop extends World S where
  pos : 0 < e
  le : e ≤ d
  valid : M.Valid

theorem Stage.span (h : Stage P) (he : 0 < e) (hd : e ≤ d) : Span P d e :=
  ⟨h, he, hd⟩

theorem Span.works (h : Span P d e) : P.Works d e :=
  h.peeler h.pos h.le

theorem Span.frame (h : Span P d e) (n) : Frame (P.seam d e n) :=
  ⟨h.toWorld, h.pos, h.le, h.works.seam n⟩

/-- Relative error of transporting the product of `z` and `y` to
the width-`d` cut `x`, modulo the wall. -/
def err (M : S.Seam d e) (z : (S.t.T d).Cut)
    (y : (S.ET C e).Cut) (x : (S.ET C d).Cut) : ℝ :=
  gap (z.tensor y) (M.wall C ⊔ M.lift C x) / M.m

def Reaches (P : S.Peeler) (z : ℕ → (S.t.T d).Cut)
    (y : (S.ET C e).Cut) (x : (S.ET C d).Cut) : Prop :=
  Tendsto (fun n => err (P.seam d e n) (z n) y x) atTop (𝓝 0)

omit [Compatible R] in
theorem carries_iff (P : S.Peeler) (F : Profile K.G)
    (X : S.Ecut C d) (Y : S.Ecut C e) :
    P.Carries d e F X Y ↔
      Reaches P (fun n => (P.seam d e n).multiplier F) Y.ofDual X.ofDual := by
  unfold Peeler.Carries Reaches
  simp only [Seam.defect_eq]
  rfl

open Seam

/-! ### Tensor shuffling in the triangle -/

section
omit [Compatible R]

private theorem fits_iso (X Y : R.Bundle) (i : IsoA X.obj Y.obj)
    (j : IsoA X.gen Y.gen) (e : X.map Y i.hom = j.hom) : X.Fits Y j :=
  (show X.mapIso Y i = j from IsoA.ext e) ▸ X.fits_mapIso Y i

theorem fits_assoc (X Y Z : R.Bundle) :
    ((X.tensor Y).tensor Z).Fits (X.tensor (Y.tensor Z)) (tAssoc X.gen Y.gen Z.gen) :=
  fits_iso _ _ _ _ (X.map_tAssoc_hom Y Z)

private theorem fits_shuttle (X Y Z : R.Bundle) :
    ((X.tensor Z).tensor Y).Fits (X.tensor (Y.tensor Z)) (shuttle X.gen Y.gen Z.gen) := by
  have h : (Z.tensor Y).Fits (Y.tensor Z) (tBraid Z.gen Y.gen) :=
    fits_iso _ _ _ _ (Z.map_tBraid_hom Y)
  exact (fits_assoc X Z Y).trans ((Bundle.Fits.refl X).tensor h)

private theorem lift_mono (M : S.Seam d e) (h : x ≤ x') :
    M.lift C x ≤ M.lift C x' := by
  rw [lift_eq, lift_eq]
  exact Mor.push_mono _ (Sb.tensor_mono h le_rfl)

end

/-- The normalized cost of the cheap carrier slot at width `v`. -/
def toll (M : S.Seam d e) (v : ℝ) : ℝ :=
  ((K.energy M.B).toReal + (v - M.B.mass)*M.B.moment)/M.m

theorem Span.tendsto_toll (h : Span P d e) {v} (hv : e ≤ v) :
    Tendsto (fun n => toll (P.seam d e n) v) atTop (𝓝 0) := by
  have hl := h.works.charge.const_mul (1+v)
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl ?_ ?_
  · intro n
    have g := (h.works.seam n)
    exact div_nonneg (add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (by rw [g.mass]; linarith [g.pos]) (Profile.moment_nonneg _))) g.pos.le
  · intro n
    let M := P.seam d e n
    change toll M v ≤ (1+v)*M.charge
    rw [toll, Seam.charge, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (h.works.seam n).pos.le
    rw [mul_add]
    have hv₀ := h.pos.trans_le hv
    exact add_le_add (le_mul_of_one_le_left ENNReal.toReal_nonneg (by linarith))
      (mul_le_mul_of_nonneg_right (by linarith [M.B.mass_nonneg]) M.B.moment_nonneg)

namespace Frame

variable (h : Frame M)
include h

theorem broad : M.B.mass < e := by
  rw [h.valid.mass]
  exact sub_lt_self _ h.valid.pos

theorem paid : (S.t.T e).degree.Paid M.N :=
  h.kernel_paid h.valid.regular h.broad

private theorem rk_N : rk M.N = M.m :=
  h.valid.rank_N h.toFitted

theorem carrier_val {v : ℝ} (hv : e ≤ v) :
    ((S.t.T v).degree (S.l.kernel v M.B)).toReal / M.m = -toll M v := by
  rw [toll, h.kernel_deg h.valid.regular (h.broad.trans_le hv),
    EReal.toReal_coe, ← neg_div, neg_add']

theorem disj (x : (S.ET C d).Cut) :
    M.wall C ⊓ M.lift C x = ⊥ :=
  (PeelFiber.generic_valid R).disj_big C (h.valid.generic_cross h.toFitted) x

theorem lifted (hx : (S.ET C d).degree.Paid x) :
    (Triangle S C d e).degree.Paid (M.lift C x) := by
  rw [lift_eq]
  exact (fits_shuttle (S.t.T d) (S.t.T e) C).feed.paid.mpr (Bundle.paid_tensor hx h.paid)

theorem wall_clear (hc : C.Neutral) :
    (Triangle S C d e).degree (M.wall C) = 0 := by
  rw [wall_eq, Bundle.degree_apply, (fits_assoc (S.t.T d) (S.t.T e) C).d_transport]
  have hd : ((S.t.T d).tensor (S.t.T e)).d M.D = 0 := h.valid.clear
  have hp : ((S.t.T d).tensor (S.t.T e)).Rational M.D :=
    Bundle.d_ne_bot.mp (by rw [hd]; exact EReal.zero_ne_bot)
  rw [Bundle.d_tensor hp (Bundle.paid_iff.mp C.degree.paid_top), hd, Bundle.d_top, hc.deg,
    EReal.coe_zero, zero_mul, zero_mul, add_zero]

private theorem lifted_top (hc : C.Neutral) :
    ((Triangle S C d e).degree (M.lift C ⊤)).toReal / M.m =
      -toll M e * rk (⊤ : (S.ET C d).Cut) := by
  rw [lift_eq, Bundle.degree_apply, (fits_shuttle (S.t.T d) (S.t.T e) C).d_transport]
  change (((S.ET C d).tensor (S.t.T e)).degree _).toReal / _ = _
  rw [Bundle.val_tensor (S.ET C d).degree.paid_top h.paid,
    Bundle.degree_apply, Bundle.d_top, (h.et hc (h.pos.le.trans h.le)).deg,
    EReal.toReal_coe, zero_mul, zero_add, mul_div_right_comm, N, h.carrier_val le_rfl]

theorem upside
    (hx : (S.ET C d).degree.Paid x) (hx' : (S.ET C d).degree.Paid x')
    (hl : x ≤ x') (t : ℝ) :
    (Triangle S C d e).degree.upside (M.lift C x) (M.lift C x') t ≤
      M.m * (S.ET C d).degree.upside x x' t := by
  rw [lift_eq, lift_eq, (fits_shuttle (S.t.T d) (S.t.T e) C).feed.upside
    (Bundle.paid_tensor hx h.paid) (Sb.tensor_mono hl le_rfl)]
  have k := Bundle.upside_rect hx hx' h.paid hl t 0
  rwa [add_zero, h.rk_N, upside_early (h.phase.tape.neutral h.pos.le) _ le_rfl,
    mul_zero, add_zero] at k

variable {z z' : (S.t.T d).Cut}

theorem err_nonneg (z : (S.t.T d).Cut) (y : (S.ET C e).Cut) (x : (S.ET C d).Cut) :
    0 ≤ err M z y x := div_nonneg (gap_nonneg ..) h.valid.pos.le

theorem err_mono (hx : x ≤ x') (hy : y' ≤ y) (hz : z' ≤ z) :
    err M z' y' x' ≤ err M z y x :=
  div_le_div_of_nonneg_right ((gap_mono_left (Sb.tensor_mono hz hy) _).trans
    (gap_anti_right (sup_le_sup le_rfl (lift_mono M hx)) _)) h.valid.pos.le

theorem estimate (hc : C.Neutral) {r s p : ℝ} (hp : p ≤ 0)
    (hx : (S.ET C d).degree.Paid x)
    (hz : (S.t.T d).degree.Paid z) (hy : (S.ET C e).degree.Paid y)
    (hy' : (S.ET C e).degree.downside ⊥ y s ≤ 0) (t : ℝ) :
    (t - (r+s)) * err M z y ((S.ET C d).degree.course x t) ≤
      (t - p) * err M z y x +
      rk y * ((S.t.T d).degree.downside ⊥ z r / M.m) +
      (S.ET C d).degree.upside x ⊤ p +
      toll M e * rk (⊤ : (S.ET C d).Cut) := by
  let D := (Triangle S C d e).degree
  let E := (S.ET C d).degree
  have hn := (h.phase.tape.neutral (h.pos.le.trans h.le)).tensor (h.et hc h.pos.le)
  have hu := E.course_paid x t
  have hl := E.course_le x t
  rw [err, ← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (D.squeeze hn.nonpos hp (Bundle.paid_tensor hz hy)
    (h.lifted hu) (h.lifted hx) (h.lifted E.paid_top) (h.wall_clear hc)
    (lift_mono M hl) (lift_mono M le_top) (h.disj _) _ _
    ((h.upside hu hx hl _).trans
      (mul_nonpos_of_nonneg_of_nonpos h.valid.pos.le (E.course_upside x t))))
    h.valid.pos.le).trans ?_
  unfold D
  rw [sub_div, add_div, add_div, mul_div_assoc,
    h.lifted_top hc, neg_mul, sub_neg_eq_add]
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) le_rfl
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((Bundle.downside_tensor hz hy r s).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (rk_nonneg _) hy'))) h.valid.pos.le
  · exact (div_le_iff₀' h.valid.pos).mpr (h.upside hx E.paid_top le_top _)

end Frame

/-! ### Transport in the thin limit -/

namespace Span

variable (h : Span P d e)
include h

variable {z z' : ℕ → (S.t.T d).Cut}

theorem mono (hr : Reaches P z y x) (hz : ∀ n, z' n ≤ z n)
    (hy : y' ≤ y) (hx : x ≤ x') : Reaches P z' y' x' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun n => (h.frame n).err_nonneg ..)
    (fun n => (h.frame n).err_mono hx hy (hz n))

/-- A product of high cuts landing asymptotically inside `x`
also lands inside its upper part, with arbitrary strict index loss. -/
theorem transport (hc : C.Neutral) {r s t : ℝ} (ht : r+s < t)
    (hx : (S.ET C d).degree.Paid x)
    (hz : ∀ n, (S.t.T d).degree.Paid (z n))
    (lim : Tendsto (fun n => (S.t.T d).degree.downside ⊥ (z n) r / (P.seam d e n).m)
      atTop (𝓝 0))
    (hr : Reaches P z y x) :
    Reaches P z ((S.ET C e).degree.course y s) ((S.ET C d).degree.course x t) := by
  let D := (S.ET C d).degree
  let E := (S.ET C e).degree
  let u := E.course y s
  have hl : Reaches P z u x := h.mono hr (fun _ => le_rfl) (E.course_le ..) le_rfl
  unfold Reaches at hl
  refine tendsto_order.mpr ⟨fun ε he => .of_forall (fun n =>
    he.trans_le ((h.frame n).err_nonneg ..)), fun ε he => ?_⟩
  have he' := mul_pos (sub_pos.mpr ht) he
  obtain ⟨p, hp, hp'⟩ := ((eventually_le_atBot (0 : ℝ)).and
    ((D.tendsto_upside le_top hx D.paid_top).eventually (gt_mem_nhds he'))).exists
  have hk := (((hl.const_mul (t - p)).add (lim.const_mul (rk u))).add_const
    (D.upside x ⊤ p)).add ((h.tendsto_toll le_rfl).mul_const (rk (⊤ : (S.ET C d).Cut)))
  rw [mul_zero, mul_zero, add_zero, zero_add, zero_mul, add_zero] at hk
  filter_upwards [hk.eventually (gt_mem_nhds hp')] with n hn
  exact lt_of_mul_lt_mul_left
    (((h.frame n).estimate hc hp hx (hz n) (E.course_paid y s) (E.course_downside y s)
      t).trans_lt hn) (sub_nonneg.mpr ht.le)

/-- The straight multiplier has negligible downside cost at 0. -/
theorem cheap :
    Tendsto (fun n => (S.t.T d).degree.downside ⊥ ((P.seam d e n).multiplier 0) 0 /
        (P.seam d e n).m) atTop (𝓝 0) := by
  refine (h.tendsto_toll h.le).congr fun n => ?_
  rw [multiplier, add_zero, Degree.downside_eq_upside, Degree.gain_bot,
    upside_early (h.phase.tape.neutral (h.pos.le.trans h.le)) _ le_rfl, Degree.gain, zero_mul,
    add_zero, add_zero, zero_sub, neg_div, (h.frame n).carrier_val h.le, neg_neg]

/-- Hence a carrying condition at zero profile implies carrying
for upper parts (arbitrarily small index loss). -/
theorem straight (hc : C.Neutral) (hx : (S.ET C d).degree.Paid x)
    (hr : Reaches P (fun n => (P.seam d e n).multiplier 0) y x)
    {s t : ℝ} (hst : s < t) :
    Reaches P (fun n => (P.seam d e n).multiplier 0)
      ((S.ET C e).degree.course y s) ((S.ET C d).degree.course x t) := by
  refine h.transport hc (by rwa [zero_add]) hx ?_ h.cheap hr
  intro n
  rw [multiplier, add_zero]
  exact h.kernel_paid (h.frame n).valid.regular ((h.frame n).broad.trans_le h.le)

end Span

open PeelFiber

theorem Stage.calculus (h : Stage P) : P.Calculus :=
  (generic_series h.toFitted h.peeler).calculus

theorem Span.test (h : Span P d e) : (generic R).Test P d e 1 :=
  generic_test h.toFitted h.peeler h.pos h.le

namespace Active

variable (h : Active P A B)
include h

theorem broad_span (he : A.mass < e) (hd : e ≤ d) : Span P d e :=
  h.span (A.mass_nonneg.trans_lt he) hd

theorem straight (he : A.mass < e) (hd : e ≤ d) {s t : ℝ} (hst : s < t) :
    Reaches P (fun n => (P.seam d e n).multiplier 0) (level B e s) (level B d t) := by
  rw [level_eq, level_eq]
  exact (h.broad_span he hd).straight h.coef (h.paid (he.trans_le hd)).paid
    ((carries_iff ..).mp (h.carries he hd)) hst

theorem stable (he : A.mass < e) (hd : e ≤ d) (hf : F.mass = d - e) (t : ℝ) :
    P.Carries d e F (S.rise C B t d) (S.rise C B t e) := by
  let T := (h.broad_span he hd).test
  rw [T.carries]
  apply cost_zero
  intro ε heps
  obtain ⟨s, hs : s < t, hε⟩ := ((show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin).and
    ((count_left B e t).eventually (lt_mem_nhds (sub_lt_self _ heps)))).exists
  have hr : P.Carries d e 0 (S.rise C B t d) (S.rise C B s e) :=
    (carries_iff ..).mpr (h.straight he hd hs)
  rw [T.carries] at hr
  apply (T.right hf (T.of_zero hr F) _).mono
  rw [zero_add]
  change gap (level B e t) (level B e s) ≤ ε
  rw [gap, inf_eq_right.mpr (level_mono B e hs.le)]
  exact (sub_lt_comm.mp hε).le

end Active

/-! ### Stable families -/

structure Stable (P : S.Peeler) (W : ℝ) (X : S.Ink C) : Prop extends Stage P where
  base : 0 ≤ W
  rad {d e : ℝ} {p : Nat.Primes} : p ∈ S.t.uses → W < e → e ≤ d →
    S.rad C p e d (X d) ≤ X e
  carries {d e : ℝ} {F : Profile K.G} : W < e → e ≤ d → F.mass = d - e →
    P.Carries d e F (X d) (X e)

theorem Active.steady (h : Active P A B) (t : ℝ) :
    Stable P A.mass (S.rise C B t) where
  toStage := h.toStage
  base := A.mass_nonneg
  rad hp he hd := h.rad_rise hp he hd _
  carries he hd hf := h.stable he hd hf _

def rate (X : S.Ink C) : ℝ :=
  limUnder atTop (fun w => rk (X w).ofDual / w)

-- Definitionally equal
omit [Compatible R] in
theorem rate_rise (B : S.Ink C) (t : ℝ) :
    rate (S.rise C B t) = S.kappa C B t := rfl

namespace Stable

open Combinatorics.Langlands

variable {W W' : ℝ} {X Y : S.Ink C} (h : Stable P W X)
include h

theorem pos (he : W < e) : 0 < e := h.base.trans_lt he

theorem sup (k : Stable P W' Y) : Stable P (max W W') (X ⊔ Y) where
  toStage := h.toStage
  base := le_max_of_le_left h.base
  rad hp he hd := by
    rw [Pi.sup_apply, Pi.sup_apply, rad_sup]
    rw [max_lt_iff] at he
    exact sup_le_sup (h.rad hp he.1 hd) (k.rad hp he.2 hd)
  carries he hd hf := by
    rw [max_lt_iff] at he
    exact (h.span (h.pos he.1) hd).test.rules.sup
      (h.carries he.1 hd hf) (k.carries he.2 hd hf)

theorem inf (k : Stable P W' Y) : Stable P (max W W') (X ⊓ Y) where
  toStage := h.toStage
  base := le_max_of_le_left h.base
  rad hp he hd := by
    rw [Pi.inf_apply, Pi.inf_apply]
    rw [max_lt_iff] at he
    exact le_inf ((S.rad_mono _ _ _ _ inf_le_left).trans (h.rad hp he.1 hd))
      ((S.rad_mono _ _ _ _ inf_le_right).trans (k.rad hp he.2 hd))
  carries he hd hf := by
    rw [max_lt_iff] at he
    exact (h.span (h.pos he.1) hd).test.rules.inf
      (h.carries he.1 hd hf) (k.carries he.2 hd hf)

theorem rel (F : Profile K.G) : P.Rel F X X := by
  intro ε heps
  filter_upwards [eventually_gt_atTop W] with e he
  have hr : P.Carries (e + F.mass) e F (X _) (X _) :=
    h.carries he (le_add_of_nonneg_right F.mass_nonneg) (by ring)
  exact Tendsto.eventually hr (ge_mem_nhds heps)

private theorem both :
    (∀ w, W < w → rk (X w).ofDual ≤ w * rate X) ∧
      Tendsto (fun w => rk (X w).ofDual / w) atTop (𝓝 (rate X)) := by
  obtain ⟨c,h1,h2⟩ := broad_limit (g := fun w => rk (X w).ofDual) (r := C.rank) h.base
    (fun _ _ => rk_nonneg _) (fun _ hw => (rk_mono le_top).trans_eq (h.rk_top C (h.pos hw).le))
    (fun _ _ hu hv => h.pack (h.pos hu).le (h.pos hv).le rfl
      (fun _ hp => h.rad hp hu (le_add_of_nonneg_right (h.pos hv).le))
      (fun _ hp => h.rad hp hv (le_add_of_nonneg_left (h.pos hu).le)))
  rw [rate, h2.limUnder_eq]
  exact ⟨h1,h2⟩

theorem rank_le (he : W < e) : rk (X e).ofDual ≤ e * rate X :=
  h.both.1 e he

theorem tendsto_rate : Tendsto (fun w => rk (X w).ofDual / w) atTop (𝓝 (rate X)) :=
  h.both.2

theorem rate_anti (k : Stable P W' Y) (hl : X ≤ Y) : rate Y ≤ rate X := by
  apply le_of_tendsto_of_tendsto k.tendsto_rate h.tendsto_rate
  filter_upwards [eventually_ge_atTop (0:ℝ)] with w hw
  exact div_le_div_of_nonneg_right (rk_mono (show (Y w).ofDual ≤ (X w).ofDual from hl w)) hw

theorem rate_mod (k : Stable P W' Y) :
    rate (X ⊓ Y) + rate (X ⊔ Y) = rate X + rate Y := by
  apply tendsto_nhds_unique_of_eventuallyEq
    ((h.inf k).tendsto_rate.add (h.sup k).tendsto_rate) (h.tendsto_rate.add k.tendsto_rate)
  filter_upwards with w
  rw [← add_div, ← add_div]
  exact congrArg (· / w) (rk_sup_add_rk_inf (X w).ofDual (Y w).ofDual)

/-! #### Exit bound
Each additional increment of width `F.mass` allows packing an
extra copy of the exit from the primal kernels of X through F.
-/

private theorem exit_mono (he : W < e) (hd : e ≤ d) (F : Profile K.G) :
    gap (S.slot C e F) (X e) ≤ gap (S.slot C d F) (X d) := by
  obtain ⟨p,hp⟩ := h.usable
  rw [← h.rad_slot C hp (h.pos he).le hd]
  exact (gap_anti_right (h.rad hp he hd) _).trans (gap_rad ..)

private theorem step (he : W < e) (hd : e ≤ d) (hf : F.mass = d - e) :
    rk (X e).ofDual + gap (S.slot C d F) (X d) ≤ rk (X d).ofDual := by
  let T := (h.span (h.pos he) hd).test
  have h₁ := (T.carries ..).mp (h.carries he hd hf)
  have h₂ := T.slot_full hf 0 C
  rw [add_zero, PeelFiber.port, PeelFiber.port, h.slot_bot C (h.pos he).le] at h₂
  have k := T.len hf (T.inf h₁ h₂)
  change rk ((X e).ofDual ⊓ ⊤) ≤ rk ((X d).ofDual ⊓ (S.slot C d F).ofDual) + (0 + 0) at k
  rw [add_zero, add_zero, inf_top_eq] at k
  rw [show gap (S.slot C d F) (X d) = gap (X d).ofDual (S.slot C d F).ofDual from
    gap_toDual (S.slot C d F).ofDual (X d).ofDual, gap]
  linarith only [k]

theorem exit (he : W < e) (F : Profile K.G) :
    gap (S.slot C e F) (X e) ≤ F.mass * rate X := by
  let g := gap (S.slot C e F) (X e)
  have hu (n : ℕ) : e ≤ e + n*F.mass :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) F.mass_nonneg)
  have hn (n : ℕ) : n*g ≤ rk (X (e + n*F.mass)).ofDual := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul]; exact rk_nonneg _
    | succ n ih =>
      have ed : F.mass = (e + (n.succ:ℝ)*F.mass) - (e + (n:ℝ)*F.mass) := by
        rw [Nat.cast_succ]; ring
      refine le_trans ?_ (h.step (he.trans_le (hu n)) (sub_nonneg.mp
        (F.mass_nonneg.trans ed.le)) ed)
      exact le_trans (show (n.succ:ℝ)*g ≤ n*g + g by rw [Nat.cast_succ]; exact le_of_eq (by ring))
        (add_le_add ih (h.exit_mono he (hu n.succ) F))
  by_contra! ht
  change _ < g at ht
  obtain ⟨n,hlt⟩ := exists_nat_gt (e * rate X / (g - F.mass * rate X))
  rw [div_lt_iff₀ (sub_pos.mpr ht)] at hlt
  linarith only [hlt, (hn n).trans (h.rank_le (he.trans_le (hu n)))]

/-- Gives the lower bound on intersection with every slot. -/
theorem exit_lower (he : W < e) (hf : F.mass ≤ e) :
    F.mass * (C.rank - rate X) ≤ rk (X e ⊓ S.slot C e F) := by
  have hx := h.exit he F
  rw [gap, inf_comm, h.rk_slot_fit C hf] at hx
  linarith only [hx]

omit h in
private theorem fresh (F : Profile K.G) {m : ℝ} (hm : 0 ≤ m) :
    ∃ L : Profile K.G, L.mass = m ∧ (F ⊔ L).mass = F.mass + m := by
  obtain ⟨a, ha⟩ := (F.hasCompactSupport.image
    (show Continuous (fun z : K.Z => z.1.toAdd) from continuous_fst)).bddAbove
  let L : Profile K.G := Profile.slab a (1+a) m
  have hm' : L.mass = m := by
    simp only [L, Profile.mass_slab, add_sub_cancel_right, max_eq_left zero_le_one,
      max_eq_left hm, one_mul]
  have hd : F ⊓ L = 0 := by
    ext z
    rw [Profile.inf_apply, Profile.zero_apply]
    by_cases hz : F z = 0
    · rw [hz, inf_eq_left.mpr (L.nonneg_apply z)]
    have hl : L z = 0 := Profile.bar_notMem _ _ fun k =>
      (ha ⟨z, subset_closure hz, rfl⟩).not_gt k.1.1
    rw [hl, inf_eq_right.mpr (F.nonneg_apply z)]
  refine ⟨L, hm', ?_⟩
  have e := F.mass_sup_add_mass_inf L
  rwa [hd, hm', Profile.mass_zero, add_zero] at e

theorem exit_upper (he : W < e) (hf : F.mass ≤ e) :
    rk (X e ⊓ S.slot C e F) ≤
      F.mass * (C.rank - rate X) + (e * rate X - rk (X e).ofDual) := by
  have hp := (h.pos he).le
  obtain ⟨L, hL, hFL⟩ := fresh F (sub_nonneg.mpr hf)
  rw [add_sub_cancel] at hFL
  have k := (gap_sup₂_left (S.slot C e F) (S.slot C e L) (X e)).trans
    (add_le_add le_rfl (h.exit he L))
  rw [hL, ← h.slot_sup C hp, gap, gap, h.rk_slot_fit C hFL.le,
    hFL, h.rk_slot_fit C hf, inf_comm (S.slot C e F)] at k
  rw [h.rk_kernel hp]
  linarith only [k, rk_mono (inf_le_right : S.slot C e (F ⊔ L) ⊓ X e ≤ X e)]

end Stable
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure
