module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned

/-!
# Rectangle invariance helper

If two songs agree for purposes of the played row trajectory, then
even the arithmetic rectangle itself is unchanged.
For compatibility of compact labels with plaque anchors.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open ArithmeticIntersections Arith EN

section
variable {ι : Type} [DecidableEq ι] {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
  (J : SGFun K.groupoid (Row.core C))
  {S : LMS C} {κ : ι → Lab K}
  {x y : ∀ i, S (J.row (κ i))}

private lemma fold_congr {a} (t : Tree a) (h : ∀ i ∈ a, x i = y i) :
    fold J x t = fold J y t := by
  induction t with
  | nil => rw [fold, fold]
  | single i => rw [fold, fold, h i (by simp)]
  | cat cat _ _ ih jh =>
    rw [← cat.eq] at h
    rw [fold, fold, ih, jh]
    · exact fun i hi => h i (Finset.mem_union_right _ hi)
    · exact fun i hi => h i (Finset.mem_union_left _ hi)

lemma batch_congr (a) (h : ∀ i ∈ a, x i = y i) : batch J x a = batch J y a :=
  fold_congr _ _ h

end

open Lab Compression Digit

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c} {m : Micro} {l : m.Leaf}

@[expose] def Match (s s' : h.Songs p m l) : Prop :=
  ∀ r, (s r).Sane ∧ (s' r).Sane ∧ (s r).Fully (s' r) 1

variable [ShellAPI]

set_option backward.isDefEq.respectTransparency.types false in
private lemma player_eq {G : Geo K} {Q : Choir R G p} (hq : Q.Valid)
    (u : Tuner) (H : Geo finiteKit) (x : Chip)
    {s s' : h.Songs p m l} (hs : Match s s')
    {t : ℝ} (ht : 0 ≤ t) :
    Q.player u H x s t = Q.player u H x s' t := by
  have clip (r : h.Row m l) :
      Q.clip u x s r (x.leafAmp m l * (m.M^2*t)) =
        Q.clip u x s' r (x.leafAmp m l * (m.M^2*t)) := by
    obtain ⟨a,b,g⟩ := hs r
    have ready := (hq.player (h.rate x m l r)).moves (h.msg_valid u m l r)
    have eq := ready.see_eq a.step b.step
      (show 0 ≤ x.leafAmp m l * (m.M^2*t) by positivity) (g _)
    simp only [Choir.clip, eq]
  simp only [Choir.player, clip]

variable [HaveSys] {B : Base} {T : PlaceTower} [LengthComplete B.R.G]
  (f : Festival B T R) (hf : ∀ e : (B.prime p).Eval, (f.choir e).Valid)

include hf

lemma recorded_eq (x : Chip) {s s' : h.Songs p m l} (hs : Match s s')
    {t : ℝ} (ht : 0 ≤ t) :
    f.recorded x s t = f.recorded x s' t := by
  let H := f.sky.gen.pull (R 1)
  have move := fun e => player_eq (hf e) f.tuner H x hs ht
  simp only [Festival.recorded, ← move, H]

lemma chip_eq (x : Chip) (u : TrimBits) {s s' : ∀ l, h.Songs p m l}
    (hs : ∀ l, Match (s l) (s' l)) (q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    chip f x u s q t = chip f x u s' q t := by
  apply batch_congr
  intro l _
  simp only [tail, recorded_eq f hf x (hs l) ht]

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
