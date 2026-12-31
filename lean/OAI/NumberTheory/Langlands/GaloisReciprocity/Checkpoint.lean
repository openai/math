module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glyph
public import OAI.NumberTheory.Langlands.Radial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Checking glyph and ink laws at a single width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}
variable {t : Terrain} {p : t.good} {q : Nat.Primes}

/-- Can receive a given local frame at any pitch difference. -/
theorem frame_cross (p : Nat.Primes) (j : ℤ) (Y : t.Frame L) {a b} (ab : a ≤ b) :
    ∃ X : t.Frame L, Cross p j X.val Y.val a b := by
  let I := Y.val.band.shift (-(j * logPrime p))
  let g := logPrime p * min I.lower Y.val.band.lower
  have hp : 0 < logPrime p := logPrime_pos p
  have hg : 0 < g := mul_pos hp (lt_min I.lower_pos Y.val.band.lower_pos)
  let r := (b-a+1) / g
  have hr : 0 < r := div_pos (by linarith) hg
  refine ⟨⟨⟨I,Y.val.age+r,add_pos Y.val.pos hr⟩,?_⟩,?_⟩
  · simpa [I] using Y.property
  refine ⟨(Y.val.band.shift_shift_neg _).symm,lt_add_of_pos_right _ hr,ab,?_⟩
  unfold crossDepth
  rw [mul_assoc]
  change b-a ≤ (Y.val.age+r - Y.val.age) * g
  rw [add_sub_cancel_left, div_mul_cancel₀ _ (ne_of_gt hg)]
  exact le_add_of_nonneg_right zero_le_one

variable (H : Fit T)

namespace Glyph

theorem Stable.flow {x : Glyph t T} (h : x.Stable .full) (q) (X : t.Frame L) :
    (H.flow q X).Carries (x X) :=
  fun _ _ huv => h q trivial trivial huv

include H

/-- Check each purity equation at a single width. -/
theorem Stable.pure {x : Glyph t T} (h : x.Stable .full)
    (res : ∀ {X Y : t.Frame L}, Y ≤ X → ∃ w, (T.resG X Y w).pull (x X w) = x Y w)
    (split : ∀ {X Y Z}, SplitFrame X Y Z → ∃ w, rk (x X w) = rk (x Y w) + rk (x Z w)) :
    x.Pure .full := by
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  refine ⟨h, ?_, ?_⟩
  · intro X Y w _ _ l
    exact ((h.flow H q X).back (H.res q l)).equal (h.flow H q Y) (res l) w
  · intro X Y Z w s _
    obtain ⟨u,e⟩ := split s
    rwa [H.flow_rk (h.flow H q X) w u, H.flow_rk (h.flow H q Y) w u,
      H.flow_rk (h.flow H q Z) w u]

end Glyph

namespace Ink

/-- Ink can be read from specializations (may use taller frame).
Useful even before full purity is known. -/
def Sends (i : Ink t T p) (x : Glyph t T) : Prop :=
  ∀ j (Y : t.Frame L) {a b}, a ≤ b → ∃ X : t.Frame L,
    Cross p (-j) X.val Y.val a b ∧
    ∀ w, (T.cross p X Y w a b).pull (P.sp p a b _ (x X w)) = i j Y w a b

variable {i : Ink t T p} {x : Glyph t T}

theorem For.sends (h : i.For .full x) : i.Sends x := by
  intro j Y a b ab
  obtain ⟨X,c⟩ := frame_cross p (-j) Y ab
  exact ⟨X,c,fun w => by simpa only [add_neg_cancel,h.zero trivial ab]
    using (h.cross (w := w) j trivial trivial c)⟩

include H in
theorem Sends.rad_le (h : i.Sends x) (g : x.Stable .full)
    (q j) (Y : t.Frame L) {a b u w} (ab : a ≤ b) (e : u ≤ w) :
    (T.radSR p q Y u w a b).push (i j Y w a b) ≤ i j Y u a b := by
  obtain ⟨X,c,k⟩ := h j Y ab
  rw [← k, ← k, Mor.push_le_iff, ← Mor.seq_pull, ← H.cross_radS q c e,
    Mor.seq_pull]
  apply Mor.pull_mono
  exact Mor.push_le_iff.mp (H.sp_le (g.flow H q X) p a b e)

theorem Sends.away (h : i.Sends x) (g : x.Stable .full)
    (ne : q ≠ p.val) (j) (Y : t.Frame L) {a b} (ab : a ≤ b) :
    (H.away ne Y a b).Carries (fun w => i j Y w a b) := by
  obtain ⟨X,c,k⟩ := h j Y ab
  simp_rw [← k]
  exact (H.away_sp ne (g.flow H q X) a b).back (H.crossR ne c)

theorem Pure.away_flow (h : i.Pure .full)
    (ne : q ≠ p.val) (j) (Y : t.Frame L) {a b} (ab : a ≤ b) :
    (H.away ne Y a b).Carries (fun w => i j Y w a b) :=
  fun _ _ e => h.away j ne trivial trivial e ab

/-- Sparse checkpoints for the ink invariants. -/
structure Checked (i : Ink t T p) (x : Glyph t T) : Prop where
  zero (X : t.Frame L) {a b} (ab : a ≤ b) :
    ∃ w, i 0 X w a b = P.sp p a b _ (x X w)
  periodic (j) (X : t.Frame L) {a b} (ab : a ≤ b) :
    ∃ w, i (j+t.N) X w a b = i j X w a b
  res (j) {X Y : t.Frame L} {a b} (ab : a ≤ b) (l : Y ≤ X) :
    ∃ w, (T.resR p X Y w a b).pull (i j X w a b) = i j Y w a b
  cross (j) {X Y : t.Frame L} {a b k} (c : Cross p k X.val Y.val a b) :
    ∃ w, (T.cross p X Y w a b).pull (i (j+k) X w a b) = i j Y w a b
  pre (j) (X : t.Frame L) {a b c} (ab : a ≤ b) (bc : b ≤ c) :
    ∃ w, ((P.place p).slide a b a c _).pull (i j X w a c) = i j X w a b
  suf (j) (X : t.Frame L) {a b c} (ab : a ≤ b) (bc : b ≤ c) :
    ∃ w, ((P.place p).slide a c b c _).push (i j X w a c) = i j X w b c

theorem Checked.full (h : i.Checked x) (g : x.Stable .full) (ne : q ≠ p.val)
    (s : ∀ j (Y : t.Frame L) {a b}, a ≤ b →
      (H.away ne Y a b).Carries (fun w => i j Y w a b)) : i.For .full x := by
  have z (X) {a b} (ab : a ≤ b) w :
      i 0 X w a b = P.sp p a b _ (x X w) :=
    (s 0 X ab).equal (H.away_sp ne (g.flow H q X) a b) (h.zero X ab) w
  have cr j {X Y : t.Frame L} {a b k} (c : Cross p k X.val Y.val a b) w :
      (T.cross p X Y w a b).pull (i (j+k) X w a b) = i j Y w a b :=
    ((s (j+k) X c.le).back (H.crossR ne c)).equal (s j Y c.le) (h.cross j c) w
  have rise : i.Sends x := by
    intro j Y a b ab
    obtain ⟨X,c⟩ := frame_cross p (-j) Y ab
    exact ⟨X,c,fun w => by simpa only [add_neg_cancel,z X ab] using cr j c w⟩
  exact {
    away := by
      intro j _ Y _ _ _ _ ng _ _ e ab
      exact rise.away H g ng j Y ab e
    restrict := by
      intro j X Y w a b _ _ l ab
      exact ((s j X ab).back (H.resR ne l a b)).equal (s j Y ab) (h.res j ab l) w
    cross := by intro j _ _ _ _ _ _ _ _ c; exact cr j c _
    pre := by
      intro j X w a b c _ ab bc
      exact ((s j X (ab.trans bc)).back (H.slide ne X a b a c)).equal
        (s j X ab) (h.pre j X ab bc) w
    suf := by
      intro j X w a b c _ ab bc
      exact ((s j X (ab.trans bc)).push (H.slide ne X a c b c)).equal
        (s j X bc) (h.suf j X ab bc) w
    zero := fun _ ab => z _ ab _
    periodic := by
      intro j X w _ _ _ ab
      exact (s (j+t.N) X ab).equal (s j X ab) (h.periodic j X ab) w
  }

include H

theorem check_flat (hi : i.Pure .full)
    (test : ∀ j X {a b}, a ≤ b → ∃ w, i j X w a b = i 0 X w a b) :
    i.Flat .full := by
  intro j X w _ _ _ ab
  obtain ⟨r,e⟩ := exists_ne p.val
  exact (hi.away_flow H e j X ab).equal (hi.away_flow H e 0 X ab) (test j X ab) w

theorem check_splits {i' : Ink t T p} (hi : i.Pure .full) (hi' : i'.Pure .full)
    (hx : x.Stable .full) {j}
    (test : ∀ X {a b}, a ≤ b → ∃ w, let y := P.sp p a b _ (x X w)
                                    y ⊓ i j X w a b ⊔ y ⊓ i' j X w a b = y) :
    i.Splits i' .full j x := by
  intro X w a b _ ab
  obtain ⟨r,e⟩ := exists_ne p.val
  have f := H.away_sp e (hx.flow H r X) a b
  exact ((f.inf (hi.away_flow H e j X ab)).sup
    (f.inf (hi'.away_flow H e j X ab))).equal f (test X ab) w

end Ink

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Taking glyphs from a sparse set of widths
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}
variable {t : Terrain}

/-! Two ways to get glyphs on all widths: from a single width with
fixedness, or from a cofinal set of widths. -/

namespace Fit

variable (H : Fit T)

/-- Continue slices given at one width per frame. -/
def thread (u : t.Frame L → ℝ) (k : ∀ X : t.Frame L, (T.S X (u X)).Cut) :
    Glyph t T := fun X => (H.flow ⟨2,Nat.prime_two⟩ X).strand (u X) (k X)

variable {u : t.Frame L → ℝ} {k : ∀ X : t.Frame L, (T.S X (u X)).Cut}

theorem thread_self (X : t.Frame L) :
    H.thread u k X (u X) = k X :=
  Current.strand_self ..

/-- Stable as soon as the given slices are fixed. -/
theorem thread_stable
    (fix : ∀ (X : t.Frame L) p q {w}, u X ≤ w →
      (T.radSG p X (u X) w).pull (k X) = (T.radSG q X (u X) w).pull (k X)) :
    (H.thread u k).Stable .full := by
  let r : Nat.Primes := ⟨2,Nat.prime_two⟩
  intro q X v w _ _ h
  have m : (H.flow r X).Carries (H.thread u k X) := Current.carries_strand ..
  apply m.change (H.flow_comm r q X) _ h
  intro d hd
  have g : u X ≤ u X+d := by simpa
  refine ⟨u X, ?_⟩
  rw [← m.pull g, H.thread_self]
  change (T.radSG q _ _ _).push ((T.radSG r _ _ _).pull _) = _
  rw [fix X r q g, (H.radG_iso q X g).epic.push_pull]

def spare (p : Nat.Primes) : Nat.Primes := (exists_ne p).choose

theorem spare_ne (p : Nat.Primes) : spare p ≠ p :=
  (exists_ne p).choose_spec

variable {p : t.good}

/-- Continue ink given at one width per frame. -/
def stroke (u : t.Frame L → ℝ)
    (z : ℤ → ∀ (X : t.Frame L) (a b : ℝ), Sb (P.reduce p a b (T.S X (u X)).obj)) :
    Ink t T p := fun j X w a b =>
  (H.away (spare_ne p) X a b).strand (u X) (z j X a b) w

variable {z : ℤ → ∀ (X : t.Frame L) (a b : ℝ), Sb (P.reduce p a b (T.S X (u X)).obj)}

theorem stroke_self (j) (X : t.Frame L) (a b) :
    H.stroke u z j X (u X) a b = z j X a b :=
  Current.strand_self ..

theorem stroke_for {x : Glyph t T} (g : x.Stable .full)
    (h : (H.stroke u z).Checked x) :
    (H.stroke u z).For .full x := by
  refine h.full H g (spare_ne p) ?_
  intro j X a b _
  exact Current.carries_strand ..

end Fit

/-! ## Broad widths -/

theorem Zone.mono {z : Zone} {X : t.Frame L} {u w} (h : z.allows X u)
    (e : u ≤ w) : z.allows X w := by
  cases z with
  | full => trivial
  | broad => exact lt_of_lt_of_le h e

def ceilingWidth (X : t.Frame L) : ℝ := X.val.mass+1

theorem Zone.ceiling (z : Zone) (X : t.Frame L) : z.allows X (ceilingWidth X) := by
  cases z with
  | full => trivial
  | broad => exact lt_add_one _

theorem Zone.high (z : Zone) (X : t.Frame L) (u : ℝ) : ∃ w, z.allows X w ∧ u ≤ w :=
  ⟨max (ceilingWidth X) u, mono (ceiling z X) (le_max_left ..), le_max_right ..⟩

theorem Zone.two (z : Zone) (X Y : t.Frame L) : ∃ w, z.allows X w ∧ z.allows Y w := by
  obtain ⟨w,h,e⟩ := z.high X (ceilingWidth Y)
  exact ⟨w,h,mono (z.ceiling Y) e⟩

variable {z : Zone} (H : Fit T)

namespace Glyph

/-- Continue a glyph from broad widths. -/
def expand (x : Glyph t T) : Glyph t T :=
  H.thread ceilingWidth fun X => x X _

variable {x : Glyph t T}

theorem Stable.expand_eq (h : x.Stable z) {X w} (a : z.allows X w) :
    x.expand H X w = x X w := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  exact Current.strand_match (j := H.flow p X) (x := x X) (h p) (z.ceiling X) a

theorem Stable.expand (h : x.Stable z) : (x.expand H).Stable .full := by
  refine H.thread_stable ?_
  intro X p q w e
  have g r : (T.radSG r X _ _).pull (x X (ceilingWidth X)) = x X w := by
    rw [← h r (z.ceiling X) (Zone.mono (z.ceiling X) e) e, (H.radG_iso r X e).monic.pull_push]
  exact (g p).trans (g q).symm

theorem Pure.expand (h : x.Pure z) : (x.expand H).Pure .full := by
  apply (h.stable.expand H).pure H
  · intro X Y e
    obtain ⟨w,a,b⟩ := z.two X Y
    exact ⟨w, by rw [h.stable.expand_eq H a, h.stable.expand_eq H b, h.restrict a b e]⟩
  · intro X Y Z s
    obtain ⟨v,a,b⟩ := z.two Y Z
    obtain ⟨w,c,e⟩ := z.high X v
    exact ⟨w, by
      rw [h.stable.expand_eq H c, h.stable.expand_eq H (Zone.mono a e),
        h.stable.expand_eq H (Zone.mono b e), h.split s c]⟩

end Glyph

namespace Ink

variable {p : t.good}

def expand (i : Ink t T p) : Ink t T p :=
  H.stroke ceilingWidth fun j X => i j X _

variable {i : Ink t T p} {x : Glyph t T}

theorem Pure.expand_eq (h : i.Pure z) (j) {X w a b} (e : z.allows X w) (ab : a ≤ b) :
    i.expand H j X w a b = i j X w a b := by
  apply Current.strand_match (j := H.away (Fit.spare_ne p) X a b)
    (x := fun v => i j X v a b) _ (z.ceiling X) e
  intro _ _ k l le
  exact h.away j (Fit.spare_ne p) k l le ab

theorem For.expand (h : i.For z x) (g : x.Stable z) :
    (i.expand H).For .full (x.expand H) := by
  apply H.stroke_for (g.expand H)
  change (i.expand H).Checked _
  constructor
  · intro X _ _ ab
    exact ⟨ceilingWidth X, by rw [h.expand_eq H _ (z.ceiling X) ab, g.expand_eq H (z.ceiling X),
      h.zero (z.ceiling X) ab]⟩
  · intro j X _ _ ab
    exact ⟨ceilingWidth X, by rw [h.expand_eq H _ (z.ceiling X) ab, h.expand_eq H _ (z.ceiling X) ab,
      h.periodic j (z.ceiling X) ab]⟩
  · intro j X Y _ _ ab l
    obtain ⟨w,a,b⟩ := z.two X Y
    exact ⟨w, by rw [h.expand_eq H _ a ab, h.expand_eq H _ b ab]; exact h.restrict j a b l ab⟩
  · intro j X Y _ _ _ c
    obtain ⟨w,a,b⟩ := z.two X Y
    exact ⟨w, by rw [h.expand_eq H _ a c.le, h.expand_eq H _ b c.le, h.cross j a b c]⟩
  · intro j X _ _ _ ab bc
    exact ⟨ceilingWidth X, by rw [h.expand_eq H _ (z.ceiling X) (ab.trans bc),
      h.expand_eq H _ (z.ceiling X) ab, h.pre j (z.ceiling X) ab bc]⟩
  · intro j X _ _ _ ab bc
    exact ⟨ceilingWidth X, by rw [h.expand_eq H _ (z.ceiling X) (ab.trans bc),
      h.expand_eq H _ (z.ceiling X) bc, h.suf j (z.ceiling X) ab bc]⟩

end Ink

end OAI.NumberTheory.Langlands.GaloisReciprocity
