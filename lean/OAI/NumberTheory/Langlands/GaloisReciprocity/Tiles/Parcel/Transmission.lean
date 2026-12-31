module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Pan
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Cross.Portage
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Relay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Nominal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Wave
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-!
# Sending through scaled lenses and returning at a station

In a full crossing a pressure relay gives agreement and
nondecrease for pairings with a single station flag `center`.
Across the sending pool we only ask for a nonnegative pairing,
except on a set of negligible mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Analysis.Langlands

open Logic.Langlands.Pulse Pan


namespace Cross

variable {M : Mission}

section

variable {L : Stage M} {A : Alphabet} {b c : Band}

/-- Use left specialization as station center. -/
def center (x : Cross L b c) (z : L.F.board.Flag A) : x.Z.Flag A :=
  x.low ((L.atBand .low b).flag z)

private lemma pool_eq (gb : b.Good) (gc : c.Good) (P : Finset Nat.Primes)
    (x : (L.slot .low b).Flag A) (y : (L.slot .high c).Flag A) :
    pool P x y = ∑ p ∈ P, coef L.toMill b c p *
      pairing ((Cross.mk p : Cross L b c).low x) ((Cross.mk p : Cross L b c).high y) := by
  unfold pool
  rw [← Finset.sum_attach P]
  refine Finset.sum_congr rfl fun p _ => ?_
  let z : Cross L b c := ⟨p⟩
  change z.lane.area L.toMill / _ * hit z.d x y =
    _ * pairing (z.lane.specL L.toMill x) (z.lane.specR L.toMill y)
  rw [Lane.spec_pairing gb gc, coef]
  split
  next h =>
    have ne : z.lane.den L.toMill ≠ 0 := (den_pos L.toMill gb gc p).ne'
    change _ = z.lane.den L.toMill / _ * (_ * hit z.d x y)
    field_simp
  next h =>
    have : z.lane.area L.toMill = 0 := (not_lt.mp h).antisymm (Shot.area_nonneg ..)
    rw [this, zero_div, zero_mul, zero_mul]

end

variable [Scope] [Clock]
  {L : ∀ [Tick], Stage M} {A : ∀ [Tick], Alphabet}
  {b c : ∀ [Tick], Band} {P B : ∀ [Tick], Finset Nat.Primes}
  {x : ∀ [Tick], (L.slot .low b).Flag A} {y : ∀ [Tick], (L.slot .high c).Flag A}
  {u : ∀ [Tick], Cross L b c}

/-- Even on a bad lane we have the product-of-norms bound. -/
lemma Open.loss (h : Open u) (hx : Tame x) (hy : Tame y) :
    -ink (dist x 0 * dist y 0) ≤ dot (u.low x) (u.high y) := by
  rw [ink_mul (tame_iff.mp hx) (tame_iff.mp hy)]
  apply neg_le.mp
  refine le_trans (neg_le_abs _) ((dot_abs (h.low hx) (h.high hy)).trans ?_)
  have a := h.gap_low x 0
  have b := h.gap_high y 0
  simp only [Lane.specL_zero, Lane.specR_zero] at a b
  exact mul_le_mul a b (gap_nonneg ..) (gap_nonneg ..)

open Classical Finset in
lemma broadcast (w : Often L.toMill.Works)
    (gb : Bench L.toMill .low b) (gc : Bench L.toMill .high c)
    (wid : Often (b.w = c.w ∧ b.w ≤ 1/20))
    (fast : Fast L.toMill .low .high b c P)
    (hx : Tame x) (hy : Tame y) (null : Pan.Null B)
    (test : ∀ u : ∀ [Tick], Cross L b c, Often (u.p ∈ P) → Often (u.p ∉ B) →
      0 ≤ dot (u.low x) (u.high y)) :
    0 ≤ ink (pool P x y) := by
  let d : ∀ [Tick], ℝ := dist x 0 * dist y 0
  have md : Moderate base (glim d) := by
    unfold d; rw [glim_mul]; exact (tame_iff.mp hx).mul (tame_iff.mp hy)
  let hit : ∀ [Tick], Nat.Primes → ℝ := fun p =>
    pairing ((Cross.mk p : Cross L b c).low x) ((Cross.mk p : Cross L b c).high y)
  let f : ∀ [Tick], Nat.Primes → ℝ := fun p => hit p + (if p ∈ B then d else 0)
  have pass (p : ∀ [Tick], Nat.Primes) (hp : Often (p ∈ P)) :
      0 ≤ ink (f p) := by
    by_cases h : Often (p ∈ B)
    · have ok : Open (fun [Tick] => (Cross.mk p : Cross L b c)) := by
        refine ⟨w,gb,gc,?_⟩
        pulse [fast.covers,hp,wid] with cv hp g
        exact ⟨rfl,rfl,⟨cv.good p hp,Nat.one_pos⟩,g.1⟩
      have eq : glim (f p) = glim (hit p + d) := by pulse [h] with h; simp [f,h]
      rw [ink_congr eq, ink_add]
      exact neg_le_iff_add_nonneg.mp (ok.loss hx hy)
    · have eq : glim (f p) = glim (hit p) := by pulse [often_not.mpr h] with h; simp [f,h]
      rw [ink_congr eq]
      exact test (Cross.mk p) hp (often_not.mpr h)
  have avg := ink_le_weights (t := 0) (f := f)
    (by pulse [gb.good,gc.good] with g k; exact fun _ _ => coef_nonneg _ g k _)
    (coef_mod w gb gc wid fast)
    (by rw [glim_zero]; exact moderate_zero)
    (by intro p hp; rw [ink_zero]; exact pass _ (by pulse [hp] with h; exact h.1))
  rw [ink_zero, mul_zero] at avg
  have eq : glim (∑ p ∈ P, coef L.toMill b c p * f p) =
      glim (pool P x y + (∑ p ∈ (P.filter (· ∈ B)), coef L.toMill b c p) * d) := by
    pulse [gb.good,gc.good] with g k
    simp only [f,mul_add,mul_ite,mul_zero,sum_add_distrib]
    rw [pool_eq g k, sum_mul, sum_filter]
  have n : Pan.Null (P.filter (· ∈ B)) :=
    null.sub (by pulse; exact fun _ h => (mem_filter.mp h).2)
  rw [ink_congr eq, ink_add, add_comm,
    ink_eq_zero.mpr (by rw [glim_mul]; exact (n.coef_negligible gb gc).mul_moderate md),
    zero_add] at avg
  exact avg

variable {r : ∀ [Tick], Recipe L.toMill A} {z : ∀ [Tick], L.F.board.Flag A}

/-- Reduction to a good band cannot increase norm. -/
lemma slot_le {L : ∀ [Tick], Mill} {s : ∀ [Tick], Side} (w : Often L.Works)
    (gb : Bench L s b) (z : ∀ [Tick], L.F.board.Flag A) :
    gap ((L.atBand s b).flag z) 0 ≤ gap z 0 := by
  simpa using (gb.preserve w).dist z 0

lemma Full.center_le (f : Full u) (z : ∀ [Tick], L.F.board.Flag A) :
    gap (u.center z) 0 ≤ gap z 0 := by
  refine le_trans ?_ (slot_le f.works f.b z)
  unfold center
  simpa only [low, Lane.specL_zero] using f.opens.gap_low ((L.atBand .low b).flag z) 0

lemma Full.center_tame (f : Full u) (hz : Tame z) : Tame (u.center z) :=
  hz.self.of_le (gap_nonneg ..) (f.center_le z)

private lemma center_hazy (f : Full u) (hz : Tame z) :
    Hazy (u.center z) ((u.lane.lhs L.toMill).flag z) :=
  f.haze_specL ((f.b.preserve f.works).tame hz)

abbrev Stop (u : ∀ [Tick], Cross L b c) (r : ∀ [Tick], Recipe L.toMill A) :=
  Trip L.toMill u.lane r

lemma Full.return_eq (f : Full u) (t : Stop u r) (a : Recipe.Ready r)
    (h : Steam r z) (hx : Cheap x) :
    dot (u.low x) (u.center z) = dot x ((L.atBand .low b).flag z) := by
  rw [(f.haze_specL hx.tame).gsubst_dot (f.center_tame h.tame), dot_comm,
    (center_hazy f h.tame).gsubst_dot (f.passLeft.tame hx.tame), f.boardLeft t a h hx,
    dot_comm]

lemma Full.send_le (f : Full u) (t : Stop u r) (a : Recipe.Ready r)
    (h : Steam r z) (hy : Cheap y) :
    dot ((L.atBand .high c).flag z) y ≤ dot (u.high y) (u.center z) := by
  have e := (center_hazy f h.tame).trans (f.relay t a h).1
  rw [(f.haze_specR hy.tame).gsubst_dot (f.center_tame h.tame),
    dot_comm _ (u.center z), e.gsubst_dot (f.passRight.tame hy.tame)]
  exact f.boardRight h hy

end Cross

open Logic.Langlands.Pulse

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
  {r : ∀ [Tick], Recipe L A} {z : ∀ [Tick], L.F.board.Flag A}
  {s : ∀ [Tick], Side} {c : ∀ [Tick], Band} {P : ∀ [Tick], Finset Nat.Primes}
  {y : ∀ [Tick], (L.slot s c).Flag A}

lemma send_nonneg (h : Steam r z) (gc : Bench L s c) (hy : Cheap y)
    (fast : ∀ i : ∀ [Tick], r.row, Fast L r.side s (r.band i) c P)
    (test : ∀ i : ∀ [Tick], r.cell, 0 ≤ ink (pool P (r.x i) y)) :
    0 ≤ dot ((L.atBand s c).flag z) y := by
  have d := h.send (.refl A) gc P fast hy
  simp only [Rack.run_refl, Recipe.send] at d
  exact (le_ink_avg test).trans d

open scoped BigOperators

/-- A cell witnessing the pressure lower bound, with optional penalties. -/
lemma pick_cell (h : Steam r z) (price : ∀ [Tick], r.cell → ℝ) :
    ∃ i : ∀ [Tick], r.cell,
      dot z z + ink (price i) ≤
        dot (r.x i) ((r.restrict i.1).flag z) + ink (𝔼 j, price j) := by
  have sec := h.self
  simp only [Recipe.board, Rack.run_refl] at sec
  obtain ⟨i,g⟩ := select_high (fun j => pairing (r.x j) ((r.restrict j.1).flag z) - price j)
  simp only [Finset.expect_sub_distrib] at g
  have v := ink_le g
  rw [ink_sub, ink_sub] at v
  exact ⟨i,by unfold dot at *; linarith⟩

lemma steam_limited (w : Often L.Works) (a : Recipe.Ready r) (h : Steam r z)
    (m : ∀ i : ∀ [Tick], r.cell, Limited (gap (r.x i) 0)) :
    Limited (gap z 0) := by
  obtain ⟨i,t⟩ := pick_cell h (fun _ => 0)
  simp only [Finset.expect_const Finset.univ_nonempty, ink_zero, add_zero] at t
  have q : gap z 0 ^ 2 ≤ gap (r.x i) 0 * gap z 0 := by
    rw [h.tame.power]
    refine t.trans ((le_abs_self _).trans ((dot_abs (a.cheap i).tame
      (((a.bench i.1).preserve w).tame h.tame)).trans ?_))
    exact mul_le_mul_of_nonneg_left (Cross.slot_le w (a.bench _) z) (gap_nonneg ..)
  apply (m i).of_le (gap_nonneg ..)
  rw [pow_two] at q
  rcases (gap_nonneg z 0).eq_or_lt with g|g
  · exact g.ge.trans (gap_nonneg ..)
  · exact le_of_mul_le_mul_right q g

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
