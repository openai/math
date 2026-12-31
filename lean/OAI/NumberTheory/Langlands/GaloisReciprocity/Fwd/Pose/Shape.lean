module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Trim
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotsSamples
import Mathlib.Tactic.LinearCombination

/-!
# Geometry for pose reconstruction

Some fixed boxes. Small enough that after two enlargements we are still within bandwidth;
ages grow geometrically so aligned probe samples always also see a lens from the second
box into the enlargement.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open ArithmeticIntersections

variable {L : ℝ}

/-- Enlargement. -/
structure Wider (X Y : Box L) : Prop where
  le : X ≤ Y
  age : 4 * X.age ≤ Y.age
  lo : Y.band.lo ≤ X.band.lo - X.band.hi
  hi : X.band.hi - X.band.lo ≤ Y.band.hi

/-- Constants to fix once. `S` mass one fits after small moves inside `T`.
Probe on a pair inside `T` reads passive marker on high `W`. Probe on
pair inside `W` reads passive marker on high `D`. Use `E` to test clear
cuts. Width index `w` (tape width `w+1`). -/
structure Shape (L : ℝ) where
  S : Box L
  T : Box L
  W : Box L
  D : Box L
  E : Box L
  r : ℝ
  w : ℕ
  pos : 0 < r
  mass : S.mass = 1
  st {t s : ℝ} : |s - t| ≤ r → S.shift s ≤ T.shift t
  tw : Wider T W
  wd : Wider W D
  de : Wider D E
  short : L < Real.log 2
  rat : RatBox E
  fit : E.mass < w + 1
  wpos : 0 < w

namespace Shape

theorem exists_shape (h : 0 < L) (hl : L < Real.log 2) : Nonempty (Shape L) := by
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show 0 < L / 32 by positivity)
  let a := (2 * (r : ℝ))⁻¹
  have ha : 0 < a := by unfold a; positivity
  let box (i : ℝ) (hi : 0 < i) (hi' : i ≤ 16) : Box L :=
    { band :=
        { lo := -(i*r)
          hi := i*r
          lt := neg_lt_self (by positivity)
          short := by linarith [mul_le_mul_of_nonneg_right hi' hr.le] }
      age := i^2 * a, pos := by positivity }
  have wider (i x y j z k) (he : j = 2*i) : Wider (box i x y) (box j z k) := by
    subst j
    have hage : (2*i)^2 * a = 4 * (i^2 * a) := by ring
    have hir := (mul_pos x hr).le
    have hi : 0 < i^2*a := by positivity
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hage.ge, ?_, ?_⟩ <;> dsimp only [box] <;> linarith
  let S := box 1 (by norm_num) (by norm_num)
  let T := box 2 (by norm_num) (by norm_num)
  let W := box 4 (by norm_num) (by norm_num)
  let D := box 8 (by norm_num) (by norm_num)
  let E := box 16 (by norm_num) (by norm_num)
  obtain ⟨w, hw⟩ := exists_nat_gt E.mass
  refine ⟨⟨S,T,W,D,E,r,w,hr,?_,?_,by apply wider <;> norm_num,
    by apply wider <;> norm_num,by apply wider <;> norm_num,hl,?_,by linarith,?_⟩⟩
  · dsimp [Box.mass, FBand.len, S, box, a]
    field_simp
    ring
  · intro t s h
    rw [Box.le_iff, FBand.le_iff]
    simp only [S,T,box,Box.shift_band, FBand.shift_lo, FBand.shift_hi, Box.shift_age]
    rw [abs_le] at h
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · refine ⟨⟨-(16*r), ?_⟩, ⟨16*r, ?_⟩, ⟨16^2*(2*r)⁻¹, ?_⟩⟩ <;> push_cast <;> rfl
  · exact_mod_cast E.mass_pos.trans hw

variable (g : Shape L)

/-- Positions in which readings are constructed. -/
def Near (X Y : Box L) : Prop := ∃ t, X ≤ g.W.shift t ∧ Y ≤ g.W.shift t

/-- Used in triple identity. -/
def Close (X Y : Box L) : Prop := ∃ t, X ≤ g.T.shift t ∧ Y ≤ g.T.shift t

theorem near_refl (t) : g.Near (g.W.shift t) (g.W.shift t) := ⟨t, le_rfl, le_rfl⟩

theorem close {s t} (h : |s - t| ≤ g.r) : g.Close (g.S.shift t) (g.S.shift s) :=
  ⟨t, g.st (by simpa using g.pos.le), g.st h⟩

theorem e_fit (t) : (g.E.shift t).mass < g.w + 1 := by rw [mass_shift]; exact g.fit

theorem d_fit (t) : (g.D.shift t).mass < g.w + 1 :=
  (mass_mono (shift_mono t g.de.le)).trans_lt (g.e_fit _)

variable {g} {X Y : Box L}

theorem Close.near : g.Close X Y → g.Near X Y
  | ⟨t,h,k⟩ => ⟨t, h.trans (shift_mono _ g.tw.le), k.trans (shift_mono _ g.tw.le)⟩

theorem Near.symm : g.Near X Y → g.Near Y X
  | ⟨t,h,k⟩ => ⟨t,k,h⟩

theorem Near.fit (h : g.Near X Y) : X.mass < g.w + 1 := by
  obtain ⟨t,h,_⟩ := h
  exact (mass_mono (h.trans (shift_mono _ g.wd.le))).trans_lt (g.d_fit _)

theorem Near.shift (h : g.Near X Y) (u) : g.Near (X.shift u) (Y.shift u) := by
  obtain ⟨t,h,k⟩ := h
  refine ⟨t+u, ?_⟩
  rw [← shift_shift]
  exact ⟨shift_mono _ h, shift_mono _ k⟩

end Shape

variable {q : Probe L}

/-- A sample crossing on `X` also reads `Y` against the enlarged high slot. -/
theorem Wider.lens {A B X Y : Box L} (h : Wider A B) (hl : L < Real.log 2)
    {t : ℝ} (x : X ≤ A.shift t) (y : Y ≤ A.shift t)
    (v : q.Valid) {i : Probe.Index} {p : Nat.Primes} {r : ℝ}
    (l : Lens p (-1) (q.high i) X r) :
    Lens p 1 Y (B.shift i.2) r := by
  let d := i.2 + -logPrime p
  have hx : X.age ≤ A.age := x.2
  have hy : Y.age ≤ A.age := y.2
  have ya : A.band.lo + t ≤ Y.band.lo := y.1.1
  have yb : Y.band.hi ≤ A.band.hi + t := y.1.2
  have eqlo : (shifted p (-1) (q.high i).band).lo = d := by simp [shifted, v.lo_high,d]
  have da : A.band.lo + t ≤ d :=
    (l.band.trans x.1).1.trans_eq eqlo
  have db : d ≤ A.band.hi + t :=
    eqlo ▸ ((shifted ..).lt.le.trans (l.band.trans x.1).2)
  refine ⟨?_, ?_, l.pos, l.le.trans ?_⟩
  · simp only [shifted, Box.shift_band, FBand.le_iff, FBand.shift_lo, FBand.shift_hi,
      Int.cast_one, one_mul]
    dsimp [d] at da db
    constructor <;> linarith only [ya,yb,da,db,h.lo,h.hi]
  · rw [Box.shift_age]
    linarith only [hy,h.age,A.pos]
  · simp only [aperture, Box.shift_age]
    have fwd : Y.band.lower ≤ (shifted p 1 Y.band).lower := by
      simpa [shifted, FBand.lower] using (logPrime_pos p).le
    rw [min_eq_left fwd]
    refine mul_le_mul_of_nonneg_right ?_ (logPrime_pos _).le
    have cmp : (shifted p (-1) (q.high i).band).lower ≤ 2 * Y.band.lower := by
      rw [FBand.lower, eqlo, FBand.lower]
      have diff : d ≤ Real.log 2 + Y.band.lo := by linarith only [db,A.band.short,ya,hl]
      apply (Real.exp_le_exp.mpr diff).trans
      rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
    refine (mul_le_mul_of_nonneg_left (min_le_of_right_le cmp) (sub_nonneg.mpr l.age.le)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ Y.band.lower_pos.le
    linarith only [hx,hy,h.age,(q.high i).pos,A.pos]

theorem Shape.Near.lens {g : Shape L} {X Y : Box L} (h : g.Near X Y)
    (v : q.Valid) {i : Probe.Index} {p : Nat.Primes} {r : ℝ}
    (l : Lens p (-1) (q.high i) X r) :
    Lens p 1 Y (g.D.shift i.2) r := by
  obtain ⟨_,x,y⟩ := h
  exact g.wd.lens g.short x y v l

theorem Shape.Close.lens {g : Shape L} {X Y : Box L} (h : g.Close X Y)
    (v : q.Valid) {i : Probe.Index} {p : Nat.Primes} {r : ℝ}
    (l : Lens p (-1) (q.high i) X r) :
    Lens p 1 Y (g.W.shift i.2) r := by
  obtain ⟨_,x,y⟩ := h
  exact g.tw.lens g.short x y v l

/-- The high slot fits under `D`. -/
theorem Shape.high (g : Shape L) (v : q.Valid) :
    ∀ᶠ i in q.flt, q.high i ≤ g.D.shift i.2 := by
  have lo : g.D.band.lo ≤ 0 := g.wd.lo.trans (sub_nonpos.mpr g.W.band.lt.le)
  have hi : 0 < g.D.band.hi := (sub_pos.mpr g.W.band.lt).trans_le g.wd.hi
  filter_upwards [((v.narrow.comp q.fst_outer).eventually (ge_mem_nhds hi)),
    v.age.eventually (ge_mem_nhds g.D.pos)] with i h k
  refine shift_mono _ ⟨⟨by rwa [v.lo], ?_⟩, k⟩
  simpa [FBand.len,v.lo] using h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
