module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Hop
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Detached
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Away
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Segment separation estimate

Two possible increments d,m on fresh factors A,B, each shifted
using a value in V. A string of h fresh copies, and a common control.
If any external test gives nearly the same pairing with either,
then walking by h increments d/h or walking by m/h yields nearly
the same endpoint. This works also from a nonzero starting state
(on the controls or additional factors).

Distance estimate is "negligible" on a possibly slower subscale k.
Shift test error is zero in one direction, and negligible on k
times test norm in the other.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Analysis.Langlands

open Logic.Langlands.Pulse Port


/-- Layout with h fresh slots of each kind. -/
structure Stringer (V A B W : Alphabet) (h : ℕ) where
  ctl : Port V W
  a : Fin h → Port A W
  b : Fin h → Port B W
  ca : ∀ i, ctl.Apart (a i)
  cb : ∀ i, ctl.Apart (b i)
  ab : ∀ i j, (a i).Apart (b j)
  aa : ∀ {i j}, i ≠ j → (a i).Apart (a j)
  bb : ∀ {i j}, i ≠ j → (b i).Apart (b j)

namespace Stringer

variable {V A B W : Alphabet} {h : ℕ} (g : Stringer V A B W h)
  {R : Rack}

def port (i : Fin h) : Port (A.prod B) W :=
  (g.ab i i).pair

lemma cp (i : Fin h) : g.ctl.Apart (g.port i) :=
  apart_pair _ (g.ca i) (g.cb i)

def left (s : Shift V A) (d : R.Flag A) (i : Fin h) : R.Flag W :=
  R.run (mounted (g.ca i) s) d

def right (t : Shift V B) (m : R.Flag B) (i : Fin h) : R.Flag W :=
  R.run (mounted (g.cb i) t) m

lemma left_away (s : Shift V A) (d : R.Flag A) (x : R.Flag W) (i : Fin h)
    (awayx : Away (g.port i) x) :
    Away (g.port i) (hop x (g.left s d) i.castSucc) := by
  refine up_to (fun j => Away (g.port i) (hop x (g.left s d) j)) awayx _ ?_
  intro j lt ih
  have ne : j ≠ i := by rintro rfl; exact lt_irrefl _ lt
  rw [hop_step]; apply ih.add; apply Away.scale
  exact away (mounted_apart _ _ (g.cp i) (apart_pair _ (g.aa ne) (g.ab j i))) d

lemma right_away (t : Shift V B) (m : R.Flag B) (x : R.Flag W) (i : Fin h)
    (awayx : Away (g.port i) x) :
    Away (g.port i) (hop x (g.right t m) i.castSucc) := by
  refine up_to (fun j => Away (g.port i) (hop x (g.right t m) j)) awayx _ ?_
  intro j lt ih
  have ne : j ≠ i := by rintro rfl; exact lt_irrefl _ lt
  rw [hop_step]; apply ih.add; apply Away.scale
  exact away (mounted_apart _ _ (g.cp i) (apart_pair _ (g.ab i j).symm (g.bb ne))) m

end Stringer

variable [Scope] [Clock]
  {R : ∀ [Tick], Rack}
  {V A B W : ∀ [Tick], Alphabet} {h : ∀ [Tick], ℕ}
  {s : ∀ [Tick], Shift V A} {d : ∀ [Tick], R.Flag A}
  {t : ∀ [Tick], Shift V B} {m : ∀ [Tick], R.Flag B}
  {e : HR}

/-- External test agreement on fresh factors. -/
def Compare (s : ∀ [Tick], Shift V A) (d : ∀ [Tick], R.Flag A)
    (t : ∀ [Tick], Shift V B) (m : ∀ [Tick], R.Flag B) (e : HR) : Prop :=
  ∀ {C : ∀ [Tick], Alphabet} (ctl : ∀ [Tick], C → V)
    (y : ∀ [Tick], R.Flag C), Tame y →
    trace y (fun c => t (ctl c)) m - trace y (fun c => s (ctl c)) d ∈
      Set.Icc 0 (e * gap y 0)

lemma Compare.at_step (cmp : Compare s d t m e) (g : ∀ [Tick], Stringer V A B W h)
    (i : ∀ [Tick], Fin h) (x : ∀ [Tick], R.Flag W)
    (tx : Tame x) (miss : Often (Away (g.port i) x)) :
    dot (g.right t m i) x - dot (g.left s d i) x ∈ Set.Icc 0 (e * gap x 0) := by
  let C : ∀ [Tick], Alphabet := (g.port i).piece.rest
  let p : ∀ [Tick], Port C W := rear (g.port i)
  have ex : Often (∃ y : R.Flag C, R.run p y = x) := miss
  obtain ⟨y,hy⟩ := ex.choose
  have haze := hazy_of_eq hy
  have ty := (tame_run p).mp (haze.tame tx)
  let ctl : ∀ [Tick], C → V := (descend (g.cp i)).get
  have a : trace y (fun c => s (ctl c)) d = dot (g.left s d i) x := by
    apply ink_congr; pulse [hy] with h; rw [← h]
    exact test_ambient _ _ (rear_pair _).1 s d y
  have b : trace y (fun c => t (ctl c)) m = dot (g.right t m i) x := by
    apply ink_congr; pulse [hy] with h; rw [← h]
    exact test_ambient _ _ (rear_pair _).2 t m y
  have n : gap x 0 = gap y 0 := by
    apply ink_congr; pulse [hy] with h; rw [← h]; exact norm_run ..
  rw [n, ← a, ← b]
  exact cmp ctl y ty

variable [∀ [Tick], NeZero h]

omit [Scope] [Clock] in
private lemma worst_real {R : Rack} {W : Alphabet} {k : ℕ} [NeZero k]
    (x : R.Flag W) (u v : Fin k → R.Flag W) :
    ∃ i : Fin k, ∀ j,
      dist (hop x u j) (hop x v j)^2 ≤
        2 * ((pairing (u i) (hop x u i.castSucc) - pairing (v i) (hop x u i.castSucc)) +
          (pairing (v i) (hop x v i.castSucc) - pairing (u i) (hop x v i.castSucc))) +
        dist (u i) (v i) ^ 2 * (k:ℝ)⁻¹ := by
  have step (u : Fin k → R.Flag W) (i : Fin k) :
      hop x u i.succ = coneAdd (hop x u i.castSucc) (dilate k⁻¹ (u i)) := by
    rw [hop_step, Score2.coneAdd_eq, Score2.dilate_eq]
  obtain ⟨i,hi⟩ := worst_cmp (hop x u) (hop x v) (by rw [hop_zero,hop_zero]) u v (step u) (step v)
  refine ⟨i,fun j => (hi j).trans_eq ?_⟩
  simp only [pairing_comm,div_eq_mul_inv,add_sub_assoc]

private lemma worst_hop
    (x : ∀ [Tick], R.Flag W)
    (u v : ∀ [Tick], Fin h → R.Flag W)
    (tu : ∀ i : ∀ [Tick], Fin h, Tame (u i))
    (tv : ∀ i : ∀ [Tick], Fin h, Tame (v i)) :
    ∃ i : ∀ [Tick], Fin h, ∀ j : ∀ [Tick], Fin (h+1),
      gap2 (hop x u j) (hop x v j) ≤
        2 * ((dot (u i) (hop x u i.castSucc) - dot (v i) (hop x u i.castSucc)) +
          (dot (v i) (hop x v i.castSucc) - dot (u i) (hop x v i.castSucc))) +
        gap (u i) (v i) ^ 2 * ink (h⁻¹) := by
  let i : ∀ [Tick], Fin h :=
    (worst_real x u v).choose
  refine ⟨i, fun j => ?_⟩
  have mild := (tu i).mgap (tv i)
  rw [gap_sq _ _ mild]
  unfold gap2 dot
  rw [← ink_sub, ← ink_sub, ← ink_add, ← ink_two_mul,
    ← ink_mul (moderate_ink.mp ((moderate_gap _ _).mp mild)) hinv_moderate, ← ink_add]
  apply ink_le; pulse
  exact (worst_real x u v).choose_spec j

omit [Clock] in
private lemma close {r s u v a b c k e : HR}
    (hk : Huge k)
    (hr : r^2 ≤ 2 * (a+b) + c) (hs : s^2 ≤ 2 * (a+b) + c)
    (ha : a ≤ 0) (hb : b ≤ e * v) (hc : Negligible k c)
    (he : Negligible k e)
    (hu : Moderate k u) (hv : 0 ≤ v) (tri : v ≤ s + u) :
    Negligible k r := by
  have ms : Moderate k s := by
    growth [hk, hs, ha, hb, hc, he, hu, hv, tri]
  growth [hk, hr, ha, hb, hc, he, ms, hu, hv, tri]

omit [Scope] [Clock] in
private lemma hop_bound {R : Rack} {W : Alphabet} {k : ℕ} [NeZero k]
    (x : R.Flag W) (u : Fin k → R.Flag W)
    (c : ℝ) (hc : 0 ≤ c) (hu : ∀ i, dist (u i) 0 ≤ c)
    (j : Fin (k+1)) :
    dist (hop x u j) 0 ≤ dist x 0 + c := by
  have vk : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_neZero k
  calc
    _ ≤ dist (hop x u 0) 0 + j.val * ((k:ℝ)⁻¹ * c) := by
      refine climbs (fun i => dist (hop x u i) 0) j _ ?_
      intro i
      rw [hop_step, ← Score2.dilate_eq, ← Score2.coneAdd_eq]
      have b := dist_coneAdd_le (hop x u i.castSucc) (dilate k⁻¹ (u i)) 0 0
      rw [coneAdd_zero, dist_dilate_zero _ (by positivity)] at b
      refine b.trans ?_; gcongr; exact hu i
    _ ≤ dist x 0 + k * ((k:ℝ)⁻¹ * c) := by
      rw [hop_zero]
      gcongr
      exact Nat.lt_succ_iff.mp j.isLt
    _ = _ := by rw [mul_inv_cancel_left₀ vk.ne']

private lemma gap0_run (p : ∀ [Tick], Port A B) (x : ∀ [Tick], R.Flag A) :
    gap (R.run p x) 0 = gap x 0 := by
  apply ink_congr; pulse; exact norm_run ..

private lemma tame_hop_run (p : ∀ [Tick], Fin h → Port A W)
    {x : ∀ [Tick], R.Flag W} (tx : Tame x) (td : Tame d)
    (j : ∀ [Tick], Fin (h+1)) :
    Tame (hop x (fun i => R.run (p i) d) j) := by
  rw [tame_iff] at *
  refine (tx.add td).of_le (by pulse; exact dist_nonneg) ?_
  pulse
  exact hop_bound _ _ _ dist_nonneg (fun i => (norm_run ..).le) _

/-- Segment endpoint comparison. Norm control along only the left
trajectory is needed. Typically k a very slow log scale, the number
of segments moderate-k; h is a large polynomial in a faster base. -/
lemma segment_close (k : HR) (hk : Huge k)
    (g : ∀ [Tick], Stringer V A B W h)
    (cmp : Compare s d t m e) (he : Negligible k e)
    (td : Tame d) (tm : Tame m)
    (small : Negligible k ((gap d 0 + gap m 0)^2 * ink (h⁻¹)))
    (x : ∀ [Tick], R.Flag W) (tx : Tame x)
    (miss : Often (∀ i, Away (g.port i) x))
    (norms : ∀ i : ∀ [Tick], Fin (h+1),
      Moderate k (gap (hop x (g.left s d) i) 0))
    (j : ∀ [Tick], Fin (h+1)) :
    Negligible k (gap (hop x (g.left s d) j) (hop x (g.right t m) j)) := by
  let u : ∀ [Tick], Fin h → R.Flag W := g.left s d
  let v : ∀ [Tick], Fin h → R.Flag W := g.right t m
  have tu (i : ∀ [Tick], Fin (h+1)) : Tame (hop x u i) :=
    tame_hop_run (fun i => mounted (g.ca i) s) tx td i
  have tv (i : ∀ [Tick], Fin (h+1)) : Tame (hop x v i) :=
    tame_hop_run (fun i => mounted (g.cb i) t) tx tm i
  obtain ⟨i,hi⟩ := worst_hop x u v
    (fun i => td.run (mounted (g.ca i) s)) (fun i => tm.run (mounted (g.cb i) t))
  let b : ∀ [Tick], Fin (h+1) := i.castSucc
  refine close hk (((tu j).gsq (tv j)).trans_le (hi j))
    (((tu b).gsq (tv b)).trans_le (hi b)) ?_ ?_ ?_ he (norms b)
    (gap_nonneg (hop x v b) 0) ?_
  · have hu := cmp.at_step g i _ (tu b) (by
      pulse [miss] with f; exact g.left_away s d _ _ (f _))
    exact sub_nonpos.mpr (sub_nonneg.mp hu.1)
  · exact (cmp.at_step g i _ (tv b) (by
      pulse [miss] with f; exact g.right_away t m _ _ (f _))).2
  · have a : gap (u i) 0 = gap d 0 := gap0_run _ _
    have c : gap (v i) 0 = gap m 0 := gap0_run _ _
    have le : gap (u i) (v i) ≤ gap d 0 + gap m 0 := by
      rw [← a, ← c, gap_comm (v i)]
      exact gap_triangle ..
    have nn := gap_nonneg (u i) (v i)
    have pos : 0 ≤ ink (h⁻¹) := ink_nonneg hinv_nn
    growth [small,hk,le,nn,pos]
  · exact (gap_triangle _ (hop x u b) _).trans_eq (by rw [gap_comm (hop x v b)])

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
