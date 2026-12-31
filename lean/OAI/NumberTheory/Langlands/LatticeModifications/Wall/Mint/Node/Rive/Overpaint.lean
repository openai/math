module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive.Backfill
public import OAI.NumberTheory.Langlands.AG.WK.Thickness
public import OAI.NumberTheory.Langlands.AG.EStamp.SharpChart


/-!
# Specializing vertical pushes with overpaint

`Yard.vertical_leaf`: total yard with stamps s (vertical divisor) and
t (special fibre), ink reaching the reduced vertical divisor. Suppose that
on reduced special fibre the ink reading along that locus agrees with a
**global** coefficient y. Then, for sufficiently thin s, the WK push
from s specializes (in WK itself!) to a very simple answer: Koszul class
times y.

The trick is to overpaint: extend y to a new ink on total yard, using tower
continuity for t. This ink can even have a different cap; along s we know
it can be read on the prescribed cap. Thin s+t simultaneously, until we can:

* use the new ink on s+t,
* identify both inks on s (agreement on reduction + tower continuity again).

Now that the coefficient on s extends to s+t and matches y on special
fibre, `Thickness` computes this particular specialization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

open _root_.CategoryTheory AG Space Filter

set_option autoImplicit false

namespace Rive

variable {k : Type} [Field k] {X Y : Node k}
variable {u : Map Y X}
variable {s t : EStamp X.gd}

variable {q : X.gd.Pixel} [WK.Thickness k]

/-- Thickness formula applied to ink on the product stamp. -/
private lemma Ink.coat (j : Ink (rehat X q)) (b : j.lining.ideal ≤ (s.mul t).ideal)
    (net : X.gd.CanNet) (sh : s.Sharp) (h : s.supp ∩ q.set ⊆ X.cap) :
    (slit t).kPull (WK.cPush s X.cap (j.touch h (b.trans (s.mul_le_left t)))) =
    WK.mul (meet_pre (slit t) h) (WK.koszE _ .rfl)
      (Ink.take (X := rehat X q) j (s := t) (b.trans (s.mul_le_right t))) := by
  let l : Map (slice s) (slice (X := rehat X q) (s.mul t)) :=
    via (Rive.touch h) (EStamp.cutSlice (s.mul_le_left t)) rfl
  have peel : l.kPull (Ink.take (X := rehat X q) j (s := s.mul t) b) =
      j.touch h (b.trans (s.mul_le_left t)) :=
    j.nat _ _ _
  rw [← peel, ← Ink.shrink_take (X := rehat X q) j (s.mul_le_right t) b]
  exact WK.Thickness.formula net sh l.sub
    (Ink.shrink (X := rehat X q) (s.mul_le_right t)).sub
    (meet_pre (slit t) h) _

lemma Ink.undercoat (j : Ink (rehat X q)) (b : j.lining.ideal ≤ (s.mul t).ideal)
    (net : X.gd.CanNet) (sh : s.Sharp) (h : s.supp ∩ q.set ⊆ X.cap)
    (void : Blank (t.pull u.map)) (a : _) :
    u.kPull (WK.cPush s X.cap (j.touch h (b.trans (s.mul_le_left t)))) =
    WK.mul (meet_pre u h) (WK.koszE _ .rfl) (j.val (inHat u q) a) := by
  let l := botLift u void
  let r := botLift (X := rehat X q) (inHat u q) (s := t) void
  change (l.trans (slit t)).kPull _ = _
  rw [Map.kPull_trans, j.coat b net sh h]
  have supp := ((s.pull (slit t).map).pull_supp l.map).symm.subset
  have e : r.kPull (Ink.take (X := rehat X q) j (s := t) (b.trans (s.mul_le_right t))) =
      j.val (inHat u q) a :=
    j.nat _ _ _
  rw [← e]
  refine (WK.pullG_mul l.map supp r.sub l.sub (meet_pre u h)
    (meet_pre (slit t) h) _ _).trans ?_
  rw [WK.pull_koszE]
  rfl

variable [ChartedAPI k] [WK.TowerAPI k]
  (x : Yard X) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

variable [CartierAPI]

lemma Yard.overpaint
    (c : CutOut u) (red : Reduced Y.space)
    (range : Set.range (ptMap u.f) = t.supp) (dense : Dense t.suppᶜ)
    (vertical : s.supp ⊆ t.supp)
    {i : Ink X} (a : s.supp ⊆ i.lining.supp)
    (h : s.supp ∩ q.set ⊆ X.cap)
    (y : (rehat Y (q.pull u.map)).K)
    (e : (i.pull u).read (t := plot (s.pull u.map)) (Ink.wide_pull a u) =
      (look (meet_pre u h)).kPull y) :
    ∀ᶠ n in atTop,
      ∃ h' g, u.kPull (i.push (s := x.drop p s n) g) =
        WK.mul h' (WK.koszE ((x.drop p s n).pull u.map) .rfl) y := by
  -- Extend the global class from special fibre.
  obtain ⟨j, wide, b, rfl⟩ := Yard.extend_whole (x.hat q) p (c.hat q) range red y
  -- Agreement on the reduced vertical divisor.
  have eq : i.read (t := plot s) a = j.look h (vertical.trans wide) :=
    c.look_eq (vertical.trans range.symm.subset) e
  -- Thin until j reaches the product and agrees with i on the vertical divisor.
  have both : (s.mul t).supp ⊆ j.lining.supp := by
    rw [EStamp.mul_supp]
    exact Set.union_subset (vertical.trans wide) wide
  filter_upwards [x.touch_eq p eq, x.swallow p _ both] with n ⟨hn, g, _, agree⟩ reach
  rw [x.mul] at reach
  -- Specialization of push by thickness formula.
  have sh : (x.drop p s n).Sharp := by
    apply EStamp.sharpChart x.chart
    rw [x.range]
    exact dense.mono (Set.compl_subset_compl.mpr vertical)
  have void : Blank ((x.drop p t n).pull u.map) :=
    blank_image red (by rw [x.range, range])
  refine ⟨meet_pre u hn, g, ?_⟩
  rw [Ink.push, agree]
  exact j.undercoat reach x.net sh hn void b

lemma Yard.vertical_leaf
    (c : CutOut u) (red : Reduced Y.space)
    (range : Set.range (ptMap u.f) = t.supp) (dense : Dense t.suppᶜ)
    (vertical : s.supp ⊆ t.supp)
    {i : Ink X} (a : s.supp ⊆ i.lining.supp)
    {v : Set Y.space.Pt} (hv : v = Y.cap ∨ v = Set.univ)
    (h : (s.pull u.map).supp ∩ v ⊆ Y.cap)
    (y : WK v Y.gd.steps)
    (e : (i.pull u).read (t := plot (s.pull u.map)) (Ink.wide_pull a u) =
      WK.pullG (plot (s.pull u.map)).map (lot_pre h) y) :
    ∀ᶠ n in atTop,
      ∃ h' : ((x.drop p s n).pull u.map).supp ∩ v ⊆ Y.cap,
        ∃ g : i.Reaches (x.drop p s n),
          u.kPull (i.push g) = WK.mul h' (WK.koszE _ .rfl) y := by
  obtain ⟨q, rfl⟩ : ∃ q : X.gd.Pixel, v = (q.pull u.map).set := by
    rcases hv with rfl | rfl
    · exact ⟨⟨_, X.closed, X.stable⟩, Eq.symm c.strict⟩
    · exact ⟨⊤, rfl⟩
  have h' : s.supp ∩ q.set ⊆ X.cap := by
    rw [EStamp.pull_supp] at h
    rintro z ⟨hz, vz⟩
    obtain ⟨w, rfl⟩ := range.symm.subset (vertical hz)
    exact (Set.ext_iff.mp c.strict w).mpr (h ⟨hz, vz⟩)
  exact x.overpaint p c red range dense vertical a h' y e

end Rive
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
