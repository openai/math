module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Accounts
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Facets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PanelCharges
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.PaneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-!
# Trimming and gap

Before pulsing a panel, zero out its overlap with the current activating
shape, to guarantee finite fee there. Re-using the activation radius R both
as the old radius and as the allowance per unit activating mass is compatible
with renewal at a radius growing *additively*, because the inherited part
of the pay bound enters as 2R × R × panel moment.

For a pool with approximately correct marginal on high masks, we also
bound the gap: the trimmed high input and the low input approximately
match there. We trim on a tiny fraction only, and the surface mismatch
bound costs (after normalization) a polynomial divided by low mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

open Filter

variable {s : Scale} {g : Geo} {H L : Box} {G r R M : ℝ} {A B : Alphabet}

/-- Basic pool requirements and coarse upper bound for marginal areas. -/
structure Globe (p : PanelPool g H L) : Prop extends p.Valid where
  spray : Shot.Spray p.shot g.K
  area : H.moment * L.mass ≤ 2 * p.total
  bound (X : Shape g.K) (hm : X.Mask (upper g H)) (hs : X.side = .high) :
    ∑ i, (p.shot i).area X (lower g L) ≤ 2 * X.mass * L.mass

lemma Globe.star {p : PanelPool g H L} (hp : Globe p)
    {X : Shape g.K} (hm : X.Mask (upper g H)) :
    Shot.Star p.shot X (fun _ => lower g L) :=
  ⟨fun i => (hp.on i).mask hm (.refl _), hp.spray.inj⟩

lemma Strips.of_on {K : Sky} {d : Shot} {X Y : Shape K} (hd : d.On X Y)
    {ι : Type} [Fintype ι] {Z : ι → Shape K} (m : X.Partition Z) : Strips d X Y Z :=
  ⟨hd, d.panes_left m Y, fun _ => Shot.area_nonneg ..⟩

/-- A prepared high panel. -/
structure Load (s : Scale) (G R : ℝ) (y : g.F.board.Flag A)
    (x : (g.F.slot (upper g H)).Flag A) : Prop where
  range : x.InRange (-R) R
  dist_sq : dist x ((g.F.reduce _).flag y)^2 ≤ δ s ^ 4
  pay : (g.F.fee _).pay x ≤ ↑(2*R * ((R+5*G) * H.moment))
  matched {L : Box} (hl : s.Low L) {p : PanelPool g H L} (hp : Globe p) :
    dist (p.left.flag x) (Facets.start p y)^2 ≤ δ s ^ 4

/-- Preparation witness. -/
structure Prep (s : Scale) (G R : ℝ) (y : g.F.board.Flag A)
    (x : (g.F.slot (upper g H)).Flag A) where
  board : y.InRange (-R) R
  W : Shape g.K
  valid : s.Admissible W
  cut : (g.F.slot W).Cut A
  out : y = g.F.out R cut
  fuel : g.F.fuel cut ≤ ↑(R * W.mass)
  Z : Bool → Shape g.K
  m : (upper g H).Partition Z
  kept : W.Apart (Z false)
  deleted : (Z true).mass ≤ s.c
  reg (b) : (Z b).Regular
  energy (b) : (Z b).energy ≤ G * H.moment
  keep : (g.F.proj m false).flag x = (g.F.reduce _).flag y
  delete : (g.F.proj m true).flag x = 0

variable {y : g.F.board.Flag A}

lemma Dial.prep (h : Dial s g H G r R M) (hf : g.F.Sound)
    (hy : s.Activated g R y) :
    ∃ x : (g.F.slot (upper g H)).Flag A, Nonempty (Prep s G R y x) := by
  have hd := hy.range hf
  obtain ⟨-, W, u, hw, hout, hb⟩ := hy
  obtain ⟨hs, -, -, hw', b, hHi, T, hT, h₁, h₂⟩ := id hw
  have ha : Block b T W := ⟨hs, h₁, h₂ _ _⟩
  obtain ⟨Z, hz⟩ := ha.trim (h.high.age.trans hHi.age.symm)
  have ht : ((insert H.band.lo (insert H.band.hi T)).card : ℝ) ≤ Real.exp (s.M ^ 250) := by
    have hn : (insert H.band.lo (insert H.band.hi T)).card ≤ T.card + 2 := by
      have := Finset.card_insert_le H.band.lo (insert H.band.hi T)
      have := Finset.card_insert_le H.band.hi T
      omega
    have hr : ((insert H.band.lo (insert H.band.hi T)).card : ℝ) ≤ T.card + 2 := by
      exact_mod_cast hn
    linarith [h.mesh_limit]
  have he j := h.budget.one h.high.mini.1 ht ((hz.block j).piece g.C)
  let v (j : Bool) : (g.F.slot (Z j)).Flag A :=
    if j then 0 else (g.F.reduce _).flag y
  have hspl := hf.split hz.partition
  have hm : (Z true).mass ≤ s.c :=
    (hz.deleted.starts.mass ((hz.block true).side.trans hs.symm)).trans hw'
  exact ⟨hspl.paste v, ⟨⟨hd, W, hw, u, hout, hb, Z, hz.partition, hz.apart, hm,
    fun j => (he j).1, fun j => (he j).2.trans h.energy,
    hspl.flag_paste v false, hspl.flag_paste v true⟩⟩⟩

lemma Dial.reserve (h : Dial s g H G r R M) :
    100 * R^2 * s.c ≤ δ s ^ 4 := by
  have hR : R^2 ≤ M^3 := (pow_le_pow_left₀ h.base h.large_R 2).trans
    (pow_le_pow_right₀ h.big (by decide))
  exact (mul_le_mul_of_nonneg_left h.c_small (by positivity)).trans (h.small_of (by
    nlinarith))

namespace Prep

variable {x : (g.F.slot (upper g H)).Flag A}
    (w : Prep s G R y x) (h : Dial s g H G r R M) (hf : g.F.Sound)

lemma apart (hl : s.Low L) : w.W.Apart (lower g L) := by
  obtain ⟨_, _, _, _, b, hb, _, _, hw, -⟩ := w.valid
  filter_upwards [Dial.apart g.K hl hb] with z hz
  exact hz.imp (fun h₀ => (hw z).elim id (fun e => e.trans h₀)) id

include h

lemma allowance :
    Surface.allowance w.W (w.Z false) (R*w.W.mass) 1 ≤ (R+3*G) * H.moment := by
  have he := w.m.side false
  have hm : (w.Z false).mass ≤ H.moment :=
    (show (w.Z false).mass ≤ (upper g H).mass from
      (w.m.mask false).starts.mass he).trans (box_high_mass ..).le
  have ho : (w.Z false).otherMass ≤ 1 :=
    ((w.m.mask false).starts.otherMass he).trans ((box_high_otherMass ..).le.trans h.mass)
  have hs : w.W.side = (w.Z false).side := w.valid.1.trans he.symm
  have hw := w.valid.active.pos
  have hδ : w.W.mass ≤ δ s :=
    w.valid.2.2.2.1.trans (h.c_small.trans (h.d_err.trans h.err_le))
  rw [Surface.allowance, hs, one_mul, add_mul, one_mul]
  change _ + w.W.mass * (w.Z false).otherMass +
    (R*w.W.mass + (w.Z false).mass / w.W.mass * (R*w.W.mass)) ≤ _
  rw [mul_comm R, ← mul_assoc, div_mul_cancel₀ _ hw.ne']
  have h₁ : w.W.mass * (w.Z false).otherMass ≤ 1 :=
    (mul_le_of_le_one_right hw.le ho).trans (hδ.trans h.δ_lt.le)
  have h₂ : w.W.mass * R ≤ 1 :=
    (mul_le_mul hδ h.large_R h.base (δ_pos s).le).trans h.gap
  linarith [w.energy false, one_le_mul_of_one_le_of_one_le h.mesh h.moment,
    mul_le_mul_of_nonneg_right hm h.base]

include w hf

lemma range : x.InRange (-R) R := by
  apply ((hf.split w.m).inRange_iff ..).mpr
  rintro (_|_)
  · rw [w.keep]
    exact Beam.flag_inRange _ w.board
  · rw [w.delete]
    exact ⟨Score.constant_mono (neg_nonpos.mpr h.base), Score.constant_mono h.base⟩

lemma near : dist x ((g.F.reduce _).flag y)^2 ≤ δ s ^ 4 := by
  have he (b) : (g.F.proj w.m b).flag ((g.F.reduce _).flag y) =
      (g.F.reduce (w.Z b)).flag y := congrArg (fun t => Beam.flag t y)
        (hf.toSlotLaw.res_reduce (w.m.mask b))
  have hd := dist_zero_le_abs ((g.F.reduce (w.Z true)).flag_inRange w.board)
    (Rack.rk_le_one ..)
  have hw : (upper g H).weights w.Z true ≤ s.c :=
    (div_le_self (w.Z true).mass_nonneg ((box_high_mass ..).symm ▸ h.moment)).trans w.deleted
  rw [(hf.split w.m).dist_sq_eq, Fintype.sum_bool, he, he, w.keep, w.delete, dist_self,
    zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, dist_comm]
  rw [abs_of_nonneg h.base] at hd
  calc
    _ ≤ s.c * R^2 := mul_le_mul hw (pow_le_pow_left₀ dist_nonneg hd 2)
      (sq_nonneg _) s.c_pos.le
    _ ≤ 100 * R^2 * s.c := by rw [mul_comm s.c]; gcongr <;> nlinarith [s.c_pos]
    _ ≤ _ := h.reserve

lemma pay : (g.F.fee _).pay x ≤ ↑(2*R * ((R+5*G) * H.moment)) := by
  have he : (g.F.fee (w.Z false)).pay ((g.F.reduce _).flag y) ≤
      ↑(2*R * ((R+3*G) * H.moment)) := by
    rw [show (g.F.reduce (w.Z false)).flag y = _ from congrArg _ w.out]
    exact (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.pay_out hf w.valid.active w.cut h.base w.fuel (w.reg false) w.kept).trans
      (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (w.allowance h)
        (by linarith [h.base])))
  apply (pay_le_toll _ _ h.base).trans
  apply (hf.toSlotLaw.toll_le_proj w.m h.high_account.reg w.reg (by linarith [h.base])
    (w.range h hf)).trans
  rw [Fintype.sum_bool, w.keep, w.delete, Fee.toll, Fee.toll, hf.fee_total (w.reg true),
    hf.fee_total (w.reg false), Fee.pay_zero, zero_add]
  apply (add_le_add (add_le_add le_rfl (add_le_add he le_rfl)) le_rfl).trans
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [mul_le_mul_of_nonneg_left (w.energy false) h.base,
    mul_le_mul_of_nonneg_left (w.energy true) h.base,
    mul_le_mul_of_nonneg_left h.high_account.prod h.base]

private lemma gap (d : Shot) (hd : d.On (upper g H) (lower g L)) :
    d.area (upper g H) (lower g L) *
      dist ((g.F.left d _ _).flag x)
        ((g.F.right d _ (lower g L)).flag ((g.F.reduce _).flag y))^2 ≤
    d.area (w.Z true) (lower g L) * R^2 +
      d.area (w.Z false) (lower g L) * _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.gap y d (w.Z false) (lower g L) ^ 2 := by
  rw [(Strips.of_on hd w.m).dist_sq hf.toFocusLaw hf.toSlotLaw w.m, Fintype.sum_bool,
    w.delete, w.keep, Beam.flag_zero]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (Shot.area_nonneg ..)
  rw [dist_comm]
  apply pow_le_pow_left₀ dist_nonneg _ 2
  exact (dist_zero_le_abs (Beam.flag_inRange _ (Beam.flag_inRange _ w.board))
    (Rack.rk_le_one ..)).trans (abs_of_nonneg h.base).le

variable {p : PanelPool g H L}

private lemma mismatch (hl : s.Low L) (hp : Globe p) :
    ∑ i, (p.shot i).area (w.Z false) (lower g L) *
      _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.gap y (p.shot i) (w.Z false) (lower g L) ^ 2 ≤ 32 * M^3 * H.moment := by
  have e := _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.sum_gap hf w.valid.active w.cut h.base w.fuel
    (hp.star (w.m.mask false)) (w.reg false) w.kept
    (fun _ => (h.low_account hl).reg) (fun _ => w.apart hl)
  rw [← w.out] at e
  have := h.base
  have := h.g0
  have := H.moment_pos
  apply e.trans
  calc
    _ ≤ (2*R)^2 * (2 * ((R+3*G) * H.moment)) := by gcongr; exact w.allowance h
    _ ≤ (2*M)^2 * (2 * ((M+3*M) * H.moment)) := by
      have := h.mpos
      gcongr
      exacts [h.large_R, h.large_R, h.large_G]
    _ = _ := by ring

lemma matched (hl : s.Low L) (hp : Globe p) :
    dist (p.left.flag x) (Facets.start p y)^2 ≤ δ s ^ 4 := by
  apply le_of_mul_le_mul_left _ hp.pos
  rw [Facets.start, hp.toValid.dist_sq_eq]
  simp_rw [hp.toValid.res_left, hp.toValid.res_right]
  apply (Finset.sum_le_sum fun i _ => w.gap h hf _ (hp.on i)).trans
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have := L.mass_pos
  have := H.moment_pos
  calc
    _ ≤ 2 * (w.Z true).mass * L.mass * R^2 + 32 * M^3 * H.moment :=
      add_le_add (mul_le_mul_of_nonneg_right
        (hp.bound _ (w.m.mask true) (w.m.side true)) (sq_nonneg _)) (w.mismatch h hf hl hp)
    _ ≤ 2 * s.c * L.mass * R^2 + 32 * M^3 * H.moment := by
      gcongr
      exact w.deleted
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_right h.reserve L.mass_pos.le
      have h₂ := mul_le_mul_of_nonneg_right (h.low_slack hl) H.moment_pos.le
      have h₃ := mul_le_mul_of_nonneg_right hp.area (show 0 ≤ δ s ^ 4 by positivity)
      have h₄ := mul_le_mul_of_nonneg_right h.moment (show 0 ≤ L.mass * δ s ^ 4 by positivity)
      have h₅ : 0 ≤ L.mass * δ s ^ 4 := by positivity
      linarith

end Prep

lemma Dial.load (h : Dial s g H G r R M) (hf : g.F.Sound)
    (hy : s.Activated g R y) :
    ∃ x : (g.F.slot (upper g H)).Flag A, Load s G R y x := by
  obtain ⟨x, ⟨w⟩⟩ := h.prep hf hy
  exact ⟨x, w.range h hf, w.near h hf, w.pay h hf, fun hl _ hp => w.matched h hf hl hp⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj
