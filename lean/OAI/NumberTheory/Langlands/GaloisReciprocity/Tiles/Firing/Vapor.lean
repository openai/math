module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing.Capacity
import OAI.NumberTheory.Langlands.PairD1
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Mismatch at detached bands (fixed sample)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing

open Logic.Langlands.Pulse Real
open scoped BigOperators

variable [Scope] [Clock]

variable [Tick] {A : Alphabet}

private lemma stretch_d {S : Static} {X : Screen S} {x y : X.Flag A}
    (hx : x.InRange 0 1) (hy : y.InRange 0 1) :
    dist (stretch x) (stretch y) ^ 2 ≤ (2*cap)^2 * (2 * x.d1 y) := by
  have eq (v : X.Flag A) : stretch v = coneAdd (dilate (2*cap) v) (.constant (-cap)) := by
    rw [Score2.dilate_eq,Score2.coneAdd_eq]
    exact Score2.toScore_injective (Score.addConst_eq_add ..)
  calc
    _ ≤ (2*cap * dist x y) ^ 2 := by
      apply pow_le_pow_left₀ dist_nonneg
      rw [eq,eq]
      exact (dist_coneAdd_le ..).trans_eq (by
        rw [dist_self,add_zero,dist_dilate _ _ (by linarith [cap_ge])])
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have a := (abs_le.mp (x.abs_pair_sub_le_d1 y zero_le_one (hx.mono (by norm_num) le_rfl))).2
      have b := (abs_le.mp (x.abs_pair_sub_le_d1 y zero_le_one (hy.mono (by norm_num) le_rfl))).1
      rw [dist_sq_eq, ← pairing_self, ← pairing_self, Score2.pairing_eq,
        Score2.pairing_eq, Score2.pairing_eq]
      linarith [Score.pair_comm x.toScore y.toScore]

omit [Scope] [Clock] [Tick] in
private lemma flat_clip {S : Static} {X : Screen S} {x : X.Flag A} (hx : x.InRange 0 1) :
    x ⊓ Score2.constant 1 ⊔ Score2.constant 0 = x := by
  apply Score2.toScore_injective
  simp only [Score2.toScore_sup,Score2.toScore_inf,Score2.toScore_constant,
    inf_eq_left.mpr hx.2, sup_eq_left.mpr hx.1]

variable {L : Mill} {r : Recipe L A} {d : (plan r).Draw}

private lemma one_loss (w : L.F.Sound) (g : Charge d)
    (X Y : Shape L.K) (s : Shot) :
    s.area X Y *
      dist ((L.F.left s X Y).flag ((L.F.reduce X).flag d.y))
        ((L.F.right s X Y).flag ((L.F.reduce Y).flag d.y)) ^ 2 ≤
        ((2*cap)^2 * 2) * L.F.mismatch s X Y d.cut 0 1 := by
  have slot (Z) : (L.F.reply Z d.cut).InRange 0 1 :=
    (L.F.reduce Z).flag_inRange (w.range_resp g.active d.cut)
  have left := (L.F.left s X Y).flag_inRange (slot X)
  have right := (L.F.right s X Y).flag_inRange (slot Y)
  simp only [y_eq,map_stretch,Surface.mismatch,flat_clip left,flat_clip right]
  refine (mul_le_mul_of_nonneg_left (stretch_d left right) (s.area_nonneg X Y)).trans_eq ?_
  ring

def burn (r : Recipe L A) (b : Band) : ℝ :=
  |(b.shape L.D r.side).energy / b.vol r.side| + 2*r.N + r.N * reserve r

variable {b : Band}

lemma bill (h : Law r) (fp : 0 < grep fuel) (g : Charge d) (hb : b.Good) :
    Surface.allowance d.source (b.shape L.D r.side) (tank r) 1 ≤ burn r b * r.tank b := by
  let X := b.shape L.D r.side
  rw [Surface.allowance, side d, g.mass]
  change 1 * (X.energy + r.mass * X.otherMass) + (1 + X.mass / r.mass) * _ ≤ _
  have m := h.mass_pos
  have m' := h.mpos
  have pos := hb.mp
  have vol := hb.vol_pos r.side
  have o := hb.other_pos r.side
  have c := h.crest_pos
  have n := N_pos r
  rw [show X.mass = b.m from h.works.law.mass hb _, burn, one_mul,
    add_mul _ _ (r.tank b), add_mul _ _ (r.tank b)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · calc
      X.energy ≤ |X.energy / b.vol r.side| * b.vol r.side :=
        (div_le_iff₀ vol).mp (le_abs_self _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        unfold Recipe.tank Band.vol
        gcongr <;> linarith
  · calc
      _ ≤ r.mass * (2 * b.other r.side) :=
        mul_le_mul_of_nonneg_left (h.works.law.other hb _) m.le
      _ = 2*r.N * (r.m * b.other r.side) := by unfold Recipe.mass; ring
      _ ≤ _ := by
        unfold Recipe.tank
        gcongr <;> linarith
  · have rr := reserve_nn r fp
    calc
      _ = reserve r * (b.m + r.mass) * r.crest := by unfold tank; field_simp; ring
      _ ≤ reserve r * (r.N*b.m + r.mass) * (b.other r.side + r.crest) := by
          have := le_mul_of_one_le_left pos.le (N_ge r)
          gcongr; linarith
      _ = _ := by unfold Recipe.mass Recipe.tank; ring

lemma echo (h : Law r) (fp : 0 < grep fuel) (g : Charge d) (hb : b.Good)
    (rb : (b.shape L.D r.side).Regular) (ab : d.source.Apart (b.shape L.D r.side)) :
    (L.fee r.side b).toll cap ((L.atBand r.side b).flag d.y) ≤
      ↑((2*cap * burn r b) * r.tank b : ℝ) := by
  have w := h.works.sound
  rw [y_eq,map_stretch,mul_assoc]
  apply toll_stretch
  · exact ((L.atBand _ _).flag_inRange (w.range_resp g.active d.cut)).bounded
  · exact (w.pay_reply g.active _ _ g.low _ rb ab).trans (EReal.coe_le_coe (bill h fp g hb))

lemma loss (h : Law r) (fp : 0 < grep fuel) (g : Charge d) (hb : b.Good)
    (rb : (b.shape L.D r.side).Regular) (ab : d.source.Apart (b.shape L.D r.side))
    {Y : Shape L.K} (ry : Y.Regular) (ay : d.source.Apart Y) (sy : Y.Short)
    {ι : Type} [Fintype ι] (D : ι → Shot) (sp : Shot.Spray D L.K) :
    0 ≤ friction (b.shape L.D r.side) Y D d.y ∧
    friction (b.shape L.D r.side) Y D d.y ≤
      ((2*cap)^2 * 4 * burn r b) * r.tank b := by
  refine ⟨Finset.sum_nonneg (fun i _ =>
    mul_nonneg ((D i).area_nonneg ..) (sq_nonneg _)), ?_⟩
  have w := h.works.sound
  have star : Shot.Star D (b.shape L.D r.side) (fun _ => Y) :=
    ⟨fun i => ⟨sp.valid i, hb.short .., sy⟩, sp.inj⟩
  have a := w.matching g.active _ _ g.low D _ _ star rb ab (fun _ => ry) (fun _ => ay)
    0 1 le_rfl le_rfl zero_le_one
  rw [sub_zero] at a
  refine (Finset.sum_le_sum (fun i _ => one_loss w g _ _ (D i))).trans ?_
  rw [← Finset.mul_sum]
  have t := a.trans (mul_le_mul_of_nonneg_left (bill h fp g hb) (by norm_num))
  refine (mul_le_mul_of_nonneg_left t (by positivity)).trans_eq ?_
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing
